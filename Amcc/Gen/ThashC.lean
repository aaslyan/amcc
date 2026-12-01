import Amcc.Gen.Thash
import Amcc.Gen.Calls
import Amcc.Gen.RbtreeProof
import Amcc.Logic.Fresh
import Amcc.Gen.ZeroProof

/-!
# `Thash` in memory

What the memory of a `Thash` field holds (`Amcc/Gen/Thash.lean`), and the
facts about it every operation's proof uses.

* `Th`: a field, its key and the key's type (as `RbtreeC.Tr` for trees).
* `hashV`: the generated hash, `bswap32(hi32((k ^ (k >> 33)) · 0xBF58476D1CE4E5B9))`, on a key
  value; `ev_hashMixExpr`, `ev_hashExpr`, and `hash_call` say the C computes it.
* `Chain m f p xs`: from pointer `p`, the rows `xs` linked through field `f`,
  the last one `NULL`.
* `Bk`: the bucket block `b` holds `nb` chain heads; chain `i` is linked and
  holds rows whose stored hash is their key's, and is `i` modulo `nb`.
* `Rep m o rs`: at owner `o` the set `rs` of rows (a list without
  duplicates; its order means nothing): `buckets_n` is `0` (no block yet,
  no rows) or a power of two at least 4 with the block `Bk`, the chains are
  `rs` between them, every row's flag is set, no two rows have one key, the
  count is `rs.length`, and the owner, the rows and the block are separate.
  (That the memory has no block at or past its counter, `Mem.Fresh`, is not
  the index's: the operations that allocate take it, and every call keeps it.)

The view is a set because the chains' order is not the client's: an insert
pushes on a chain, growth reverses chains. `Find` is a function of the set
because keys are unique (`find_unique`).
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.ThashC

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.RbtreeC (encPtr decKey key_eq)
open Amcc.Gen.Rbtree (SepOn)

/-- One `Thash` field: its context, its key (a field of the element) and the
key's type. -/
structure Th where
  c : FieldCtx
  key : Ident
  kt : ScalarTy
  deriving Repr

namespace Th

variable (t : Th)

abbrev bE : Ident := t.c.pfN "buckets_elems"
abbrev bN : Ident := t.c.pfN "buckets_n"
abbrev cnt : Ident := t.c.pfN "n"
abbrev nx : Ident := Thash.nextF t.c
abbrev hv : Ident := Thash.hashF t.c
abbrev inl : Ident := Thash.inF t.c

/-- A row's fields the index reads: the key and its three. -/
def rowFields : List Ident := [t.key, t.nx, t.hv, t.inl]
/-- The row fields it writes: all but the key. -/
def wFields : List Ident := [t.nx, t.hv, t.inl]
/-- The owner's three. -/
def parFields : List Ident := [t.bE, t.bN, t.cnt]

/-- **A usable field**: its names are distinct. Decidable, checked per schema. -/
def Valid : Prop := (t.rowFields ++ t.parFields).Nodup

instance : Decidable t.Valid := by unfold Valid; exact inferInstance

/-- A row's key, as a number (`none` if the field is missing or of another type). -/
def keyN (m : Mem) (r : Path) : Option Nat := decKey t.kt (rdP m r t.key)

end Th

/-! ## The hash -/

/-- Byte-swap of a 32-bit word (`Thash.hashExpr`). -/
def bswap32 (h : UInt32) : UInt32 :=
  (((h &&& (0xFF : UInt32)) <<< (24 : UInt32)) ||| ((h &&& (0xFF00 : UInt32)) <<< (8 : UInt32))) |||
  (((h >>> (8 : UInt32)) &&& (0xFF00 : UInt32)) ||| (h >>> (24 : UInt32)))

/-- `bswap32(hi32((x ^ (x >> 33)) · Thash.hashMul))` on a 64-bit word. -/
def mix (x : UInt64) : UInt32 :=
  bswap32 ((((x ^^^ (x >>> 33)) * Thash.hashMul) >>> 32).toUInt32)

/-- The generated hash of a key value. -/
def hashV : Value → UInt32
  | .u8 a => mix a.toUInt64
  | .u32 a => mix a.toUInt64
  | .u64 a => mix a
  | _ => 0

theorem ev_hashMixExpr {σ : CSubset.Store} {e : Expr} {x : UInt64}
    (he : evalExpr σ e = .ok (.u64 x)) :
    evalExpr σ (Thash.hashMixExpr e) = .ok (.u64 ((x ^^^ (x >>> 33)) * Thash.hashMul)) := by
  simp [Thash.hashMixExpr, evalExpr, he, evalBin, evalShr, bind, Except.bind]

theorem ev_hashExpr {σ : CSubset.Store} {e : Expr} {h : UInt32}
    (he : evalExpr σ e = .ok (.u32 h)) :
    evalExpr σ (Thash.hashExpr e) = .ok (.u32 (bswap32 h)) := by
  simp [Thash.hashExpr, evalExpr, he, evalBin, evalShl, evalShr, bswap32, bind, Except.bind]

theorem decKey_inj {kt : ScalarTy} {v w : Value} {k : Nat} (hv : decKey kt (some v) = some k)
    (hw : decKey kt (some w) = some k) : v = w := by
  cases kt <;> cases v <;> cases w <;> simp [decKey] at hv hw <;> subst hv <;>
    simp_all [UInt8.toNat_inj, UInt32.toNat_inj, UInt64.toNat_inj]

/-- Key value widened to `UInt64`, matching `(uint64_t)key`. -/
def keyU64 : Value → UInt64
  | .u8 a => a.toUInt64
  | .u32 a => a.toUInt64
  | .u64 a => a
  | _ => 0

/-- `Hash(key)` returns the hash, writing nothing. -/
theorem hash_call {p : Program} {c : FieldCtx} {kt : ScalarTy}
    (hlk : lookupFun p (c.fn "Hash") = .ok (Thash.hashDef c kt)) {v : Value}
    (hk : (decKey kt (some v)).isSome) (m : Mem) (d : Nat) :
    callAt p d m (c.fn "Hash") [v] = .ok (m, some (.u32 (hashV v))) := by
  have hcast : evalCast .u64 v = .ok (.u64 (keyU64 v)) := by
    cases kt <;> cases v <;> simp [decKey] at hk <;> rfl
  have hmix : mix (keyU64 v) = hashV v := by
    cases kt <;> cases v <;> simp [decKey] at hk <;> rfl
  let x0 : UInt64 := keyU64 v
  let x1 : UInt64 := (x0 ^^^ (x0 >>> 33)) * Thash.hashMul
  let h1 : UInt32 := (x1 >>> 32).toUInt32
  let loc0 : Env := [("key", v), ("_x", .u64 0), ("_h", .u32 0)]
  have hfr : buildFrame m (Thash.hashDef c kt) [v] = .ok loc0 := rfl
  refine callAt_val hlk hfr rfl ?_
  refine s_var (w := .u64 x0) rfl (by
      have he : evalExpr (m.toStore loc0) (rv "key") = .ok v := ev_var (m := m) (loc := loc0) rfl
      simp only [evalExpr, he, bind, Except.bind, hcast, x0]) ?_
  generalize hl1 : loc0.set "_x" (.u64 x0) = loc1
  have h1x : loc1.get? "_x" = some (.u64 x0) := by rw [← hl1]; rfl
  refine s_var (w := .u64 x1) (by rw [h1x]; rfl) (ev_hashMixExpr (ev_var h1x)) ?_
  generalize hl2 : loc1.set "_x" (.u64 x1) = loc2
  have h2x : loc2.get? "_x" = some (.u64 x1) := by rw [← hl2, Env.get?_set_self, h1x]; rfl
  have h2h : (loc2.get? "_h").isSome := by rw [← hl2, Env.get?_set_ne _ (by decide), ← hl1]; rfl
  refine s_var (w := .u32 h1) h2h (by
      have he : evalExpr (m.toStore loc2) (rv "_x") = .ok (.u64 x1) := ev_var h2x
      have hlt : (32 : UInt64) < 64 := by decide
      simp only [evalExpr, he, evalBin, evalShr, evalCast, hlt, ↓reduceIte, bind, Except.bind, h1]) ?_
  generalize hl3 : loc2.set "_h" (.u32 h1) = loc3
  have h3h : loc3.get? "_h" = some (.u32 h1) := by
    rw [← hl3, Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h2h; rw [hw]; rfl
  exact ex_ret (x_ret_some (by
      have he : evalExpr (m.toStore loc3) (rv "_h") = .ok (.u32 h1) := ev_var h3h
      rw [ev_hashExpr he]
      simp only [h1, x1, x0, ← hmix, mix])) ⟨rfl, rfl⟩

/-- The bucket of a hash: `h & (nb - 1)` is `h mod nb` for `nb` a power of two. -/
theorem band_mask (h : UInt32) {j : Nat} (hj : j ≤ 30) :
    (h &&& (UInt32.ofNat (2 ^ j) - 1)).toNat = h.toNat % 2 ^ j := by
  have hp : 2 ^ j ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hj
  have h1 : (UInt32.ofNat (2 ^ j)).toNat = 2 ^ j := by
    rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  have h2 : (UInt32.ofNat (2 ^ j) - 1).toNat = 2 ^ j - 1 := by
    rw [UInt32.toNat_sub, h1]; simp; omega
  rw [UInt32.toNat_and, h2, Nat.and_two_pow_sub_one_eq_mod]

/-! ## Chains, buckets, the representation -/

/-- From `p`, the rows `xs` linked through `f`, the last one's `f` `NULL`. -/
def Chain (m : Mem) (f : Ident) : Option Path → List Path → Prop
  | p, [] => p = none
  | p, x :: xs => p = some x ∧ ∃ n, rdP m x f = some (encPtr n) ∧ Chain m f n xs

/-- A block's value, as the read of its root. -/
theorem readMem_root (m : Mem) (b : Nat) : readMem m ⟨.blk b, []⟩ = m.hp.get? b := by
  simp only [readMem, Root.isRo, Bool.false_eq_true, ↓reduceIte, Store.readPath, Store.rootVal, Mem.toStore]
  cases Heap.get? m.hp b <;> rfl

theorem readMem_wrA_ne {m : Mem} {b : Nat} {vs : List Value} {n : Nat} {w : Value} {P : Path}
    (h : P.root ≠ .blk b) : readMem (wrA m b vs n w) P = readMem m P := by
  rcases P with ⟨r, st⟩
  cases r with
  | glob g => rfl
  | ro g => rfl
  | blk c =>
    have hc : c ≠ b := fun e => h (by rw [e])
    simp only [readMem, Root.isRo, Bool.false_eq_true, ↓reduceIte, Store.readPath, Mem.toStore, wrA, Store.rootVal, Heap.get?_set_ne _ hc]

theorem overlaps_root_ne {p q : Path} (h : p.root ≠ q.root) : p.overlaps q = false := by
  simp [Path.overlaps, h]

theorem Chain.keep {m m' : Mem} {f : Ident} :
    ∀ {p : Option Path} {xs : List Path}, (∀ x ∈ xs, rdP m' x f = rdP m x f) → Chain m f p xs → Chain m' f p xs
  | _, [], _, h => h
  | _, x :: xs, hk, ⟨hp, n, hn, hc⟩ =>
    ⟨hp, n, by rw [hk x (by simp)]; exact hn, Chain.keep (fun y hy => hk y (by simp [hy])) hc⟩

theorem Chain.readable {m : Mem} {f : Ident} :
    ∀ {p : Option Path} {xs : List Path}, Chain m f p xs → ∀ x ∈ xs, (rdP m x f).isSome
  | _, [], _, _, h => by cases h
  | _, y :: ys, ⟨_, n, hn, hc⟩, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [hn]; rfl
    · exact Chain.readable hc x hx

theorem Chain.head {m : Mem} {f : Ident} : ∀ {p : Option Path} {xs : List Path}, Chain m f p xs → p = xs.head?
  | _, [], h => h
  | _, _ :: _, h => h.1

/-- The `n`-th row's link is the next row, or `NULL` after the last. -/
theorem Chain.get {m : Mem} {f : Ident} :
    ∀ {p : Option Path} {xs : List Path}, Chain m f p xs → ∀ n (h : n < xs.length), rdP m xs[n] f = some (encPtr xs[n+1]?)
  | _, [], _, n, h => by simp at h
  | _, x :: xs, ⟨_, nx, hn, hc⟩, 0, _ => by simp [hn, hc.head]; cases xs <;> rfl
  | _, x :: xs, ⟨_, nx, hn, hc⟩, n + 1, h => by
    have := Chain.get hc n (by simp at h; omega)
    simpa using this

/-- Unlinking the head: the chain starts at the next row. -/
theorem Chain.remove_head {m m' : Mem} {f : Ident} {q : Path} {post : List Path} {p : Option Path}
    (hc : Chain m f p (q :: post)) (hk : ∀ x ∈ post, rdP m' x f = rdP m x f) : Chain m' f post.head? post := by
  obtain ⟨-, n, -, hc'⟩ := hc
  rw [← hc'.head]; exact hc'.keep hk

/-- Unlinking a row after `pp`: `pp` now links to the row after it. -/
theorem Chain.remove_after {m m' : Mem} {f : Ident} {pp q : Path} {post : List Path} :
    ∀ {pre : List Path} {p : Option Path}, Chain m f p (pre ++ pp :: q :: post) →
      (∀ x ∈ pre ++ post, rdP m' x f = rdP m x f) → rdP m' pp f = some (encPtr post.head?) →
      Chain m' f p (pre ++ pp :: post)
  | [], p, ⟨hp, _, _, _, _, _, hc⟩, hk, hpp => by
    refine ⟨hp, post.head?, hpp, ?_⟩
    rw [← hc.head]; exact hc.keep (fun x hx => hk x (by simp [hx]))
  | x :: pre, p, ⟨hp, n, hn, hc⟩, hk, hpp =>
    ⟨hp, n, by rw [hk x (by simp)]; exact hn, Chain.remove_after hc (fun y hy => hk y (by
      rcases List.mem_append.mp hy with h | h <;> simp [h])) hpp⟩

/-- Taking `q` out of the chain that holds it takes it out of all of them. -/
theorem flatten_set_erase {α : Type} [BEq α] [LawfulBEq α] {q : α} :
    ∀ {L : List (List α)} {i : Nat} (h : i < L.length), q ∈ L[i] → L.flatten.Nodup →
      (L.set i (L[i].erase q)).flatten = L.flatten.erase q
  | [], i, h, _, _ => by simp at h
  | l :: L, 0, _, hq, _ => by
    simp only [List.set_cons_zero, List.flatten_cons, List.getElem_cons_zero] at hq ⊢
    exact (List.erase_append_left _ hq).symm
  | l :: L, i + 1, h, hq, hnd => by
    simp only [List.set_cons_succ, List.flatten_cons, List.getElem_cons_succ] at hq ⊢
    have hqL : q ∈ L.flatten := List.mem_flatten.mpr ⟨_, List.getElem_mem _, hq⟩
    rw [List.flatten_cons, List.nodup_append] at hnd
    have hql : q ∉ l := fun h' => hnd.2.2 q h' q hqL rfl
    rw [List.erase_append_right _ hql, flatten_set_erase (by simpa using h) hq hnd.2.1]

/-- A write inside block `b`, when the footprint covers the block. -/
theorem PWrites.wrA {W : Path → Prop} {m m' : Mem} (h : PWrites W m m') {b : Nat} (hb : W ⟨.blk b, []⟩)
    (vs : List Value) (n : Nat) (w : Value) : PWrites W m (Amcc.Logic.wrA m' b vs n w) := by
  refine ⟨by simpa using h.1, fun r hr hs => ?_⟩
  have hroot : r.root ≠ .blk b := fun e => by
    have := hr _ hb; simp [Path.overlaps, e] at this
  rw [readMem_wrA_ne hroot]; exact h.2 r hr hs

theorem wrA_fresh {m : Mem} (hf : m.Fresh) {b : Nat} (hb : (m.hp.get? b).isSome) (vs : List Value) (n : Nat)
    (w : Value) : (Amcc.Logic.wrA m b vs n w).Fresh := by
  intro x hx
  have hbl := hf.lt hb
  simp only [Amcc.Logic.wrA] at hx ⊢
  rw [Heap.get?_set_ne _ (by omega)]
  exact hf x hx

theorem wrP_fresh {m : Mem} (hf : m.Fresh) (q : Path) (f : Ident) (w : Value) : (wrP m q f w).Fresh :=
  wrAt_fresh hf _ w

namespace Th

variable (t : Th)

/-- Row `r` sits in bucket `i` of `nb`: its key decodes, its stored hash is
its key's, and the hash is `i` modulo `nb`. -/
def Placed (m : Mem) (nb i : Nat) (r : Path) : Prop :=
  ∃ kv, rdP m r t.key = some kv ∧ (decKey t.kt (some kv)).isSome ∧ rdP m r t.hv = some (.u32 (hashV kv)) ∧
    (hashV kv).toNat % nb = i

/-- The bucket block `b` holds the heads of the chains `chs`, `nb` of them. -/
def Bk (m : Mem) (b nb : Nat) (chs : List (List Path)) : Prop :=
  readMem m ⟨.blk b, []⟩ = some (.arr (chs.map (fun ch => encPtr ch.head?))) ∧ chs.length = nb ∧
    ∀ i (h : i < chs.length), Chain m t.nx chs[i].head? chs[i] ∧ ∀ r ∈ chs[i], t.Placed m nb i r

/-- A bucket count: a power of two, at least 4, at most `2^30`. -/
def IsPow (nb : Nat) : Prop := ∃ j, 2 ≤ j ∧ j ≤ 30 ∧ nb = 2 ^ j

/-- **Memory `m` holds the set `rs` at owner `o`.** -/
def Rep (m : Mem) (o : Path) (rs : List Path) : Prop :=
  ∃ nb chs, rdP m o t.bN = some (.u32 (UInt32.ofNat nb)) ∧
    rdP m o t.cnt = some (.u32 (UInt32.ofNat rs.length)) ∧
    ((nb = 0 ∧ rdP m o t.bE = some .null ∧ chs = []) ∨
     (IsPow nb ∧ ∃ b, rdP m o t.bE = some (.ptr ⟨.blk b, []⟩) ∧ t.Bk m b nb chs ∧
        o.root ≠ .blk b ∧ ∀ r ∈ rs, r.root ≠ .blk b)) ∧
    chs.flatten.Perm rs ∧ rs.Nodup ∧ (∀ r ∈ rs, rdP m r t.inl = some (.bool true)) ∧
    rs.Pairwise (fun a b => t.keyN m a ≠ t.keyN m b) ∧ SepOn o rs ∧ rs.length + 2 < 2 ^ 29

end Th

/-- With keys unique, the row of key `k` is the first. -/
theorem find_unique {α : Type} {f : α → Option Nat} {k : Nat} :
    ∀ {rs : List α} {r : α}, rs.Pairwise (fun a b => f a ≠ f b) → r ∈ rs → f r = some k →
      rs.find? (fun a => f a == some k) = some r
  | [], _, _, h, _ => by cases h
  | a :: rs, r, hp, hr, hk => by
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp hr with rfl | hr
    · simp [hk]
    · have hne : f a ≠ some k := fun e => hp.1 r hr (e.trans hk.symm)
      have hne' : (f a == some k) = false := by simpa using hne
      rw [List.find?_cons, hne']
      exact find_unique hp.2 hr hk

theorem find_none {α : Type} {f : α → Option Nat} {k : Nat} {rs : List α} (h : ∀ r ∈ rs, f r ≠ some k) :
    rs.find? (fun a => f a == some k) = none :=
  List.find?_eq_none.mpr (fun r hr => by simpa using h r hr)

/-! ## Any key (card `thash-strkey`)

The proofs above the key do not care what it is: `KeyR` is what they use of
it — its type, the row fields it is read from, the read, and the hash — and
`G` is a `Thash` field with any key. `Th` (a scalar field) is `G` with the
key `scalarKey` (`Th.toG`); its definitions above stay, and say the same
(`Th.rep_iff`, `Th.ready_iff`). -/

/-- How a `Thash` reads a row's key: the key's type, the fields it is read
from, the read, the hash. The key depends only on its fields, and a key that
reads has readable fields. -/
structure KeyR where
  K : Type
  [deq : DecidableEq K]
  flds : List Ident
  get : Mem → Path → Option K
  hash : K → UInt32
  frame : ∀ {m m' : Mem} {r : Path}, (∀ f ∈ flds, rdP m' r f = rdP m r f) → get m' r = get m r
  readable : ∀ {m : Mem} {r : Path} {k : K}, get m r = some k → ∀ f ∈ flds, (rdP m r f).isSome

attribute [instance] KeyR.deq

/-- A `Thash` field with any key; `uniq`: `unique:Y` (card `thash-nonunique`:
`unique:N` drops the distinct-keys conjunct of `Rep`). -/
structure G where
  c : FieldCtx
  kr : KeyR
  uniq : Bool := true

namespace G

variable (t : G)

abbrev bE : Ident := t.c.pfN "buckets_elems"
abbrev bN : Ident := t.c.pfN "buckets_n"
abbrev cnt : Ident := t.c.pfN "n"
abbrev nx : Ident := Thash.nextF t.c
abbrev hv : Ident := Thash.hashF t.c
abbrev inl : Ident := Thash.inF t.c

/-- A row's fields the index reads: the key's and its three. -/
def rowFields : List Ident := t.kr.flds ++ [t.nx, t.hv, t.inl]
/-- The row fields it writes: all but the key's. -/
def wFields : List Ident := [t.nx, t.hv, t.inl]
/-- The owner's three. -/
def parFields : List Ident := [t.bE, t.bN, t.cnt]

/-- **A usable field**: its names are distinct. -/
def Valid : Prop := (t.rowFields ++ t.parFields).Nodup

instance : Decidable t.Valid := by unfold Valid; exact inferInstance

/-- A row's key. -/
def keyN (m : Mem) (r : Path) : Option t.kr.K := t.kr.get m r

/-- Row `r` sits in bucket `i` of `nb`: its key reads, its stored hash is its
key's, and the hash is `i` modulo `nb`. -/
def Placed (m : Mem) (nb i : Nat) (r : Path) : Prop :=
  ∃ k, t.kr.get m r = some k ∧ rdP m r t.hv = some (.u32 (t.kr.hash k)) ∧ (t.kr.hash k).toNat % nb = i

/-- The bucket block `b` holds the heads of the chains `chs`, `nb` of them. -/
def Bk (m : Mem) (b nb : Nat) (chs : List (List Path)) : Prop :=
  readMem m ⟨.blk b, []⟩ = some (.arr (chs.map (fun ch => encPtr ch.head?))) ∧ chs.length = nb ∧
    ∀ i (h : i < chs.length), Chain m t.nx chs[i].head? chs[i] ∧ ∀ r ∈ chs[i], t.Placed m nb i r

/-- **Memory `m` holds the set `rs` at owner `o`**, as `Th.Rep`. -/
def Rep (m : Mem) (o : Path) (rs : List Path) : Prop :=
  ∃ nb chs, rdP m o t.bN = some (.u32 (UInt32.ofNat nb)) ∧
    rdP m o t.cnt = some (.u32 (UInt32.ofNat rs.length)) ∧
    ((nb = 0 ∧ rdP m o t.bE = some .null ∧ chs = []) ∨
     (Th.IsPow nb ∧ ∃ b, rdP m o t.bE = some (.ptr ⟨.blk b, []⟩) ∧ t.Bk m b nb chs ∧
        o.root ≠ .blk b ∧ ∀ r ∈ rs, r.root ≠ .blk b)) ∧
    chs.flatten.Perm rs ∧ rs.Nodup ∧ (∀ r ∈ rs, rdP m r t.inl = some (.bool true)) ∧
    (t.uniq = true → rs.Pairwise (fun a b => t.keyN m a ≠ t.keyN m b)) ∧ SepOn o rs ∧ rs.length + 2 < 2 ^ 29

/-- A row ready to go in: flag clear, link and stored hash readable, key read. -/
def Ready (m : Mem) (q : Path) : Prop :=
  rdP m q t.inl = some (.bool false) ∧ (rdP m q t.nx).isSome ∧ (rdP m q t.hv).isSome ∧ (t.kr.get m q).isSome

end G

/-- With keys unique, the row of key `k` is the first (any key type). -/
theorem find_unique_k {α β : Type} [DecidableEq β] {f : α → Option β} {k : β} :
    ∀ {rs : List α} {r : α}, rs.Pairwise (fun a b => f a ≠ f b) → r ∈ rs → f r = some k →
      rs.find? (fun a => decide (f a = some k)) = some r
  | [], _, _, h, _ => by cases h
  | a :: rs, r, hp, hr, hk => by
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp hr with rfl | hr
    · simp [hk]
    · have hne : f a ≠ some k := fun e => hp.1 r hr (e.trans hk.symm)
      rw [List.find?_cons, decide_eq_false hne]
      exact find_unique_k hp.2 hr hk

theorem find_none_k {α β : Type} [DecidableEq β] {f : α → Option β} {k : β} {rs : List α}
    (h : ∀ r ∈ rs, f r ≠ some k) : rs.find? (fun a => decide (f a = some k)) = none :=
  List.find?_eq_none.mpr (fun r hr => by simpa using h r hr)

/-! ## The scalar key -/

/-- `hashV` of a key value is a function of the number it decodes to. -/
def hashN (k : Nat) : UInt32 := mix (UInt64.ofNat k)

theorem hashV_eq {kt : ScalarTy} {v : Value} {k : Nat} (h : decKey kt (some v) = some k) : hashV v = hashN k := by
  cases kt <;> cases v <;> simp [decKey] at h <;> subst h <;> simp [hashV, hashN]

/-- A scalar key: the field `key` decoded at type `kt`. -/
def scalarKey (key : Ident) (kt : ScalarTy) : KeyR where
  K := Nat
  flds := [key]
  get m r := decKey kt (rdP m r key)
  hash := hashN
  frame h := by rw [h _ (List.mem_singleton_self _)]
  readable {m r k} h f hf := by
    rw [List.mem_singleton] at hf; subst hf
    cases e : rdP m r f with
    | none => rw [e] at h; cases kt <;> simp [decKey] at h
    | some _ => rfl

namespace Th

variable (t : Th)

/-- A scalar `Thash` as one with any key. -/
def toG : G := ⟨t.c, scalarKey t.key t.kt, true⟩

theorem placed_iff {m : Mem} {nb i : Nat} {r : Path} : t.Placed m nb i r ↔ t.toG.Placed m nb i r := by
  constructor
  · rintro ⟨kv, hkv, hdk, hhv, hi⟩
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hdk
    refine ⟨k, ?_, ?_, ?_⟩
    · show decKey t.kt (rdP m r t.key) = some k
      rw [hkv]; exact hk
    · show rdP m r t.hv = some (.u32 (hashN k))
      rw [hhv, hashV_eq hk]
    · show (hashN k).toNat % nb = i
      rw [← hashV_eq hk]; exact hi
  · rintro ⟨k, hk, hhv, hi⟩
    change decKey t.kt (rdP m r t.key) = some k at hk
    cases e : rdP m r t.key with
    | none => rw [e] at hk; cases t.kt <;> simp [decKey] at hk
    | some kv =>
      rw [e] at hk
      refine ⟨kv, e, by rw [hk]; rfl, ?_, ?_⟩
      · rw [hashV_eq hk]; exact hhv
      · rw [hashV_eq hk]; exact hi

theorem bk_iff {m : Mem} {b nb : Nat} {chs : List (List Path)} : t.Bk m b nb chs ↔ t.toG.Bk m b nb chs := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun i h => ⟨(h3 i h).1, fun r hr => (t.placed_iff).mp ((h3 i h).2 r hr)⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun i h => ⟨(h3 i h).1, fun r hr => (t.placed_iff).mpr ((h3 i h).2 r hr)⟩⟩

/-- **The scalar representation is the general one.** -/
theorem rep_iff {m : Mem} {o : Path} {rs : List Path} : t.Rep m o rs ↔ t.toG.Rep m o rs := by
  constructor
  · rintro ⟨nb, chs, h1, h2, h3, hpm, hnd, hfl, hk, hsep, hlen⟩
    refine ⟨nb, chs, h1, h2, ?_, hpm, hnd, hfl, fun _ => hk, hsep, hlen⟩
    rcases h3 with h | ⟨hp, b, hb, hbk, ho, hr⟩
    · exact Or.inl h
    · exact Or.inr ⟨hp, b, hb, (t.bk_iff).mp hbk, ho, hr⟩
  · rintro ⟨nb, chs, h1, h2, h3, hpm, hnd, hfl, hk, hsep, hlen⟩
    refine ⟨nb, chs, h1, h2, ?_, hpm, hnd, hfl, hk rfl, hsep, hlen⟩
    rcases h3 with h | ⟨hp, b, hb, hbk, ho, hr⟩
    · exact Or.inl h
    · exact Or.inr ⟨hp, b, hb, (t.bk_iff).mpr hbk, ho, hr⟩

theorem valid_iff : t.Valid ↔ t.toG.Valid := Iff.rfl

end Th

end Amcc.Gen.ThashC
