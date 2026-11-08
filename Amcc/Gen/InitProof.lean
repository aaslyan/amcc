import Amcc.Gen.Init
import Amcc.Gen.Calls
import Amcc.Logic.Ex

/-!
# `Ctype.Init`: the call specification (card `t6a`)

`Init` (`Amcc/Gen/Init.lean`) writes each default in turn: the memory after
it is `wrAll m o fs` (`init_spec`), in which every listed field reads its
default (`init_reads`, the names distinct) and nothing but those fields was
written (`init_writes`). `litV t n` is the value of the literal `litOf t n`.
-/

namespace Amcc.Gen.Init

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen

/-- The value of `litOf t n`. -/
def litV : ScalarTy → Nat → Value
  | .u8, n => .u8 n.toUInt8
  | .u32, n => .u32 n.toUInt32
  | .u64, n => .u64 n.toUInt64
  | .bool, n => .bool (n != 0)

theorem ev_lit (σ : CSubset.Store) (t : ScalarTy) (n : Nat) : evalExpr σ (litOf t n) = .ok (litV t n) := by
  cases t <;> rfl

/-- The defaults written, in order. -/
def wrAll (m : Mem) (o : Path) : List (Ident × ScalarTy × Nat) → Mem
  | [] => m
  | (f, t, n) :: fs => wrAll (wrP m o f (litV t n)) o fs

variable (q : In) {p : Program}

/-- What the checker guarantees: some default, each field named once. -/
def In.Valid : Prop := q.fs ≠ [] ∧ (q.fs.map (·.1)).Nodup

instance : Decidable q.Valid := by unfold In.Valid; infer_instance

theorem rdP_isSome_wrP {m : Mem} {o : Path} {f g : Ident} (hf : (rdP m o f).isSome) (hg : (rdP m o g).isSome)
    (w : Value) : (rdP (wrP m o f w) o g).isSome := by
  by_cases h : g = f
  · subst h; rw [rdP_wrP_self hf]; rfl
  · rw [rdP_wrP_fld m o h]; exact hg

theorem body_ex {cc : Cl} {loc : Env} {o : Path} (hpar : loc.get? "parent" = some (.ptr o)) :
    ∀ (fs : List (Ident × ScalarTy × Nat)) (m : Mem), (∀ x ∈ fs, (rdP m o x.1).isSome) →
      Ex p cc (fs.map (fun (f, t, n) => set (fx "parent" f) (litOf t n))) (m.toStore loc)
        (fun σ o' => outV o' = none ∧ σ.toMem = wrAll m o fs)
  | [], m, _ => ex_nil ⟨rfl, rfl⟩
  | (f, t, n) :: fs, m, hok => by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hok (f, t, n) (by simp))
    refine ex_cons (x_set_pq hpar hw (ev_lit _ t n)) ?_
    exact body_ex hpar fs _ (fun x hx => rdP_isSome_wrP (by rw [hw]; rfl) (hok x (by simp [hx])) _)

theorem mentions (hv : q.Valid) : stmtMentions "parent" (blk (body q)) = true := by
  obtain ⟨hne, -⟩ := hv
  unfold body
  match h : q.fs, hne with
  | (f, t, n) :: fs, _ =>
    cases fs <;> simp [blk, Stmt.block, stmtMentions, lvalMentions, set, fx]

/-- **`Init()`**: each default written in turn. -/
theorem init_spec (hv : q.Valid) (hlk : lookupFun p q.name = .ok (initDef q))
    {m : Mem} {o : Path} (hown : OwnerAt q.c o) (hok : ∀ x ∈ q.fs, (rdP m o x.1).isSome) (d : Nat) :
    callAt p d m q.name (argsV q.c o) = .ok (wrAll m o q.fs, none) := by
  have hg : ∀ g, q.c.glob = some g → ∃ v, Env.get? m.glb g = some v := by
    intro g hgl
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hv.1
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hok x hx)
    have h := hown
    unfold OwnerAt at h; rw [hgl] at h; subst h
    exact glob_of_rdP hw
  have hfr := frame_fnP (c := q.c) (ps := []) (vs := []) (ls := []) (op := "Init") (r := none)
    (body := body q) hown hg (mentions q hv) (by simp) rfl
  rw [List.append_nil] at hfr
  have hpar : (frameOf q.c o [] [] []).get? "parent" = some (.ptr o) := by frame_get hown
  obtain ⟨m', hc, rfl⟩ := callAt_none (P := fun m' => m' = wrAll m o q.fs) (fd := initDef q) (ss := body q)
    hlk hfr rfl (body_ex hpar q.fs m hok)
  exact hc

/-- **After `Init`**, each listed field reads its default. -/
theorem init_reads {o : Path} : ∀ (fs : List (Ident × ScalarTy × Nat)) (m : Mem),
    (fs.map (·.1)).Nodup → (∀ x ∈ fs, (rdP m o x.1).isSome) →
    ∀ x ∈ fs, rdP (wrAll m o fs) o x.1 = some (litV x.2.1 x.2.2)
  | [], _, _, _, x, hx => by cases hx
  | (f, t, n) :: fs, m, hnd, hok, x, hx => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    have hok' : ∀ y ∈ fs, (rdP (wrP m o f (litV t n)) o y.1).isSome := fun y hy =>
      rdP_isSome_wrP (hok (f, t, n) (by simp)) (hok y (by simp [hy])) _
    rcases List.mem_cons.mp hx with rfl | hx
    · -- the first write is never overwritten
      have keep : ∀ (gs : List (Ident × ScalarTy × Nat)) (m' : Mem), (∀ y ∈ gs, y.1 ≠ f) →
          rdP (wrAll m' o gs) o f = rdP m' o f := by
        intro gs
        induction gs with
        | nil => intro _ _; rfl
        | cons y gs ih =>
          intro m' hy
          obtain ⟨g, t', n'⟩ := y
          simp only [wrAll]
          rw [ih _ (fun z hz => hy z (by simp [hz])), rdP_wrP_fld _ _ (Ne.symm (hy (g, t', n') (by simp)))]
      simp only [wrAll]
      rw [keep fs _ (fun y hy e => hnd.1 ⟨y, hy, e⟩), rdP_wrP_self (hok (f, t, n) (by simp))]
    · exact init_reads fs _ hnd.2 hok' x hx

/-- **`Init` writes the listed fields alone.** -/
theorem init_writes {o : Path} : ∀ (fs : List (Ident × ScalarTy × Nat)) (m : Mem),
    PWrites (fun w => ∃ x ∈ fs, w = fldPath o x.1) m (wrAll m o fs)
  | [], m => PWrites.refl _ m
  | (f, t, n) :: fs, m => by
    have h1 : PWrites (fun w => ∃ x ∈ (f, t, n) :: fs, w = fldPath o x.1) m (wrP m o f (litV t n)) :=
      (PWrites.refl _ m).wrP ⟨(f, t, n), by simp, rfl⟩ _
    have h2 := (init_writes fs (wrP m o f (litV t n))).mono (W' := fun w => ∃ x ∈ (f, t, n) :: fs, w = fldPath o x.1)
      (fun w ⟨x, hx, e⟩ => ⟨x, by simp [hx], e⟩)
    exact h1.trans h2

/-- `init_reads` for this ctype's defaults. -/
theorem reads (hv : q.Valid) {m : Mem} {o : Path} (hok : ∀ x ∈ q.fs, (rdP m o x.1).isSome) :
    ∀ x ∈ q.fs, rdP (wrAll m o q.fs) o x.1 = some (litV x.2.1 x.2.2) :=
  init_reads q.fs m hv.2 hok

/-- `init_writes` for this ctype's defaults. -/
theorem writes (m : Mem) (o : Path) :
    PWrites (fun w => ∃ x ∈ q.fs, w = fldPath o x.1) m (wrAll m o q.fs) :=
  init_writes q.fs m

end Amcc.Gen.Init
