import Amcc.Gen.Delptr
import Amcc.Gen.ThashGrow

/-!
# `Delptr`: the call specifications (card `t6a`)

The owner's pointer `f` (`Amcc/Gen/Delptr.lean`) is `NULL` or a heap block
`b` holding the value (`Tpool.encR`).

* `Access`: with a value, its pointer, memory unchanged (`access_some`);
  without, a new block at the counter holding `T`'s zero, the pointer
  stored (`access_new`), or the trap `trapNoMem` when the allocator refuses
  (`access_refused`).
* `Delete`: without a value nothing (`delete_none`); with one, the block
  freed and the pointer `NULL` (`delete_some`).
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Delptr

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.Tpool (encR rowP readMem_add root_ne_next)
open Amcc.Gen.ThashC (freeM allocM readMem_free_ne)

variable (q : Dp) {p : Program}

theorem glob_f {m : Mem} {o : Path} {w : Value} (hown : OwnerAt q.c o) (hw : rdP m o q.c.fld = some w) :
    ∀ g, q.c.glob = some g → ∃ v, Env.get? m.glb g = some v := by
  intro g hg
  have h := hown
  unfold OwnerAt at h; rw [hg] at h; subst h
  exact glob_of_rdP hw

theorem access_frame {m : Mem} {o : Path} (hown : OwnerAt q.c o) {w : Value} (hw : rdP m o q.c.fld = some w) :
    buildFrame m (accessDef q) (argsV q.c o) = .ok (frameOf q.c o [] [] [q.rL]) := by
  have h := frame_fnP (c := q.c) (ps := []) (vs := []) (ls := [q.rL]) (op := "Access") (r := some q.pT)
    (body := [ set (lv "_r") (.rd q.fL)
             , when (eq (rv "_r") q.nl)
                 [ .alloc "_r" q.t none, when (eq (rv "_r") q.nl) [.trap trapNoMem], set q.fL (rv "_r") ]
             , ret (rv "_r") ])
    hown (glob_f q hown hw) rfl (by simp [Dp.rL, Dp.nl]) rfl
  rwa [List.append_nil] at h

theorem delete_frame {m : Mem} {o : Path} (hown : OwnerAt q.c o) {w : Value} (hw : rdP m o q.c.fld = some w) :
    buildFrame m (deleteDef q) (argsV q.c o) = .ok (frameOf q.c o [] [] [q.rL]) := by
  have h := frame_fnP (c := q.c) (ps := []) (vs := []) (ls := [q.rL]) (op := "Delete") (r := none)
    (body := [ set (lv "_r") (.rd q.fL), when (ne (rv "_r") q.nl) [.free "_r" q.t, set q.fL q.nl] ])
    hown (glob_f q hown hw) rfl (by simp [Dp.rL, Dp.nl]) rfl
  rwa [List.append_nil] at h

theorem frame_par {o : Path} (hown : OwnerAt q.c o) :
    (frameOf q.c o [] [] [q.rL]).get? "parent" = some (.ptr o) := by frame_get hown

theorem frame_r {o : Path} (hown : OwnerAt q.c o) :
    (frameOf q.c o [] [] [q.rL]).get? "_r" = some .null := by
  revert hown; unfold OwnerAt frameOf
  cases q.c.glob <;> intro hh <;> (try subst hh) <;> simp [Env.get?, bp, nl, Dp.rL]

theorem access_body : (accessDef q).body = Stmt.block
    [ set (lv "_r") (.rd q.fL)
    , when (eq (rv "_r") q.nl)
        [ .alloc "_r" q.t none, when (eq (rv "_r") q.nl) [.trap trapNoMem], set q.fL (rv "_r") ]
    , ret (rv "_r") ] := rfl

theorem delete_body : (deleteDef q).body = Stmt.block
    [ set (lv "_r") (.rd q.fL), when (ne (rv "_r") q.nl) [.free "_r" q.t, set q.fL q.nl] ] := rfl

theorem ev_eq_nl {m : Mem} {loc : Env} {v : Option Nat} (hx : loc.get? "_r" = some (encR v)) :
    evalExpr (m.toStore loc) (eq (rv "_r") q.nl) = .ok (.bool v.isNone) := by
  rw [show eq (rv "_r") q.nl = .bin .eq (.rd (.var "_r")) (.null q.t) from rfl, ev_eq_null hx q.t]
  cases v <;> rfl

/-- **`Access`, a value there**: its pointer; memory unchanged. -/
theorem access_some (hlk : lookupFun p (q.c.fn "Access") = .ok (accessDef q))
    {m : Mem} {o : Path} (hown : OwnerAt q.c o) {b : Nat} (hr : rdP m o q.c.fld = some (encR (some b))) (d : Nat) :
    callAt p d m (q.c.fn "Access") (argsV q.c o) = .ok (m, some (encR (some b))) := by
  have hpar := frame_par q hown
  have hr0 := frame_r q hown
  have hr1 : ((frameOf q.c o [] [] [q.rL]).set "_r" (encR (some b))).get? "_r" = some (encR (some b)) := by
    rw [Env.get?_set_self, hr0]; rfl
  refine callAt_val hlk (access_frame q hown hr) (access_body q) ?_
  refine ex_cons (x_set_var hr0 (ev_pq hpar hr)) ?_
  refine ex_when (ev_eq_nl q hr1) ?_
  exact ex_ret (x_ret_some (ev_var hr1)) ⟨rfl, rfl⟩

theorem exk_when {c : Cl} {σ : CSubset.Store} {as : List Stmt} {Q : CSubset.Store → Outcome → Prop}
    {T : Nat → Prop} {e : Expr} {ss : List Stmt} {β : Bool} (he : evalExpr σ e = .ok (.bool β))
    (k : ExK p c ((if β then ss else []) ++ as) σ Q T) : ExK p c (Stmt.when e (Stmt.block ss) :: as) σ Q T := by
  refine exk_cond he ?_
  cases β
  · exact exk_cons rfl k
  · exact exk_blk k

/-- `Access` with no value, up to the allocation: the request for `T`. -/
theorem access_none_ex {m : Mem} {o : Path} (hown : OwnerAt q.c o) (hr : rdP m o q.c.fld = some .null)
    {z : Value} (hz : zeroOfTy (zeroTable p.structs) q.t = some z) {cc : Cl}
    {Q : CSubset.Store → Outcome → Prop} {T : Nat → Prop}
    (k : ∀ L, L.get? "_r" = some .null → L.get? "parent" = some (.ptr o) →
      allocReq p (m.toStore L) q.t none = .ok (⟨q.t, none⟩, z) →
      ExK p cc ([.alloc "_r" q.t none, when (eq (rv "_r") q.nl) [.trap trapNoMem], set q.fL (rv "_r")]
        ++ [ret (rv "_r")]) (m.toStore L) Q T) :
    ExK p cc [ set (lv "_r") (.rd q.fL)
             , when (eq (rv "_r") q.nl)
                 [ .alloc "_r" q.t none, when (eq (rv "_r") q.nl) [.trap trapNoMem], set q.fL (rv "_r") ]
             , ret (rv "_r") ] (m.toStore (frameOf q.c o [] [] [q.rL])) Q T := by
  have hpar := frame_par q hown
  have hr0 := frame_r q hown
  have hr1 : ((frameOf q.c o [] [] [q.rL]).set "_r" (encR none)).get? "_r" = some (encR none) := by
    rw [Env.get?_set_self, hr0]; rfl
  refine exk_cons (x_set_var hr0 (ev_pq hpar hr)) ?_
  refine exk_when (ev_eq_nl q hr1) ?_
  exact k _ hr1 (by rw [Env.get?_set_ne _ (by decide), hpar]) (by simp [allocReq, hz])

/-- **`Access`, no value, the allocator granting**: a new block at the
counter holding `T`'s zero `z`; the owner's pointer is it. -/
theorem access_new (hlk : lookupFun p (q.c.fn "Access") = .ok (accessDef q))
    {m : Mem} {o : Path} (hown : OwnerAt q.c o) (hf : m.Fresh) (hr : rdP m o q.c.fld = some .null)
    {z : Value} (hz : zeroOfTy (zeroTable p.structs) q.t = some z)
    (hg : m.al.grant m.ah ⟨q.t, none⟩ = true) (d : Nat) :
    callAt p d m (q.c.fn "Access") (argsV q.c o) =
      .ok (wrP (allocM m z ⟨q.t, none⟩) o q.c.fld (encR (some m.next)), some (encR (some m.next))) := by
  have hne : (fldPath o q.c.fld).root ≠ .blk m.next := root_ne_next hf (by simp [rdP] at hr; simp [hr])
  have hra : rdP (allocM m z ⟨q.t, none⟩) o q.c.fld = some .null := by
    simp only [rdP, allocM] at hr ⊢; rw [readMem_add hne, hr]
  rcases callAt_exk (T := fun _ => False)
      (R := fun m' r => m' = wrP (allocM m z ⟨q.t, none⟩) o q.c.fld (encR (some m.next)) ∧
        r = some (encR (some m.next)))
      hlk (access_frame q hown hr) (access_body q)
      (access_none_ex q hown hr hz (fun L hL hp hreq => by
        have hx := x_alloc_some (p := p) (c := cl p d) hL hreq hg
        have hr2 : (L.set "_r" (.ptr ⟨.blk m.next, []⟩)).get? "_r" = some (encR (some m.next)) := by
          rw [Env.get?_set_self, hL]; rfl
        have hp2 : (L.set "_r" (.ptr ⟨.blk m.next, []⟩)).get? "parent" = some (.ptr o) := by
          rw [Env.get?_set_ne _ (by decide), hp]
        refine exk_cons hx ?_
        refine exk_when (ev_eq_nl q hr2) ?_
        simp only [Option.isNone_some, Bool.false_eq_true, if_false, List.nil_append, List.cons_append]
        refine exk_cons (x_set_pq hp2 hra (ev_var hr2)) ?_
        exact exk_ret (x_ret_some (ev_var hr2)) ⟨rfl, rfl⟩))
    with ⟨m', r, hc, rfl, rfl⟩ | ⟨_, hk, _⟩
  · exact hc
  · exact hk.elim

/-- **`Access`, no value, the allocator refusing**: the trap `trapNoMem`
(`amc`'s process dies). -/
theorem access_refused (hlk : lookupFun p (q.c.fn "Access") = .ok (accessDef q))
    {m : Mem} {o : Path} (hown : OwnerAt q.c o) (hr : rdP m o q.c.fld = some .null)
    {z : Value} (hz : zeroOfTy (zeroTable p.structs) q.t = some z)
    (hg : m.al.grant m.ah ⟨q.t, none⟩ = false) (d : Nat) :
    callAt p d m (q.c.fn "Access") (argsV q.c o) = .error (.trap trapNoMem) := by
  rcases callAt_exk (T := fun k => k = trapNoMem) (R := fun _ _ => False)
      hlk (access_frame q hown hr) (access_body q)
      (access_none_ex q hown hr hz (fun L hL _ hreq => by
        have hx := x_alloc_none (p := p) (c := cl p d) hL hreq hg
        have hr2 : (L.set "_r" .null).get? "_r" = some (encR none) := by
          rw [Env.get?_set_self, hL]; rfl
        refine exk_cons hx ?_
        refine exk_when (ev_eq_nl q hr2) ?_
        simp only [Option.isNone_none, if_true, List.cons_append, List.nil_append]
        exact exk_head rfl rfl))
    with ⟨_, _, _, h⟩ | ⟨k, rfl, hc⟩
  · exact h.elim
  · exact hc

/-- **`Delete`, no value**: nothing. -/
theorem delete_none (hlk : lookupFun p (q.c.fn "Delete") = .ok (deleteDef q))
    {m : Mem} {o : Path} (hown : OwnerAt q.c o) (hr : rdP m o q.c.fld = some .null) (d : Nat) :
    callAt p d m (q.c.fn "Delete") (argsV q.c o) = .ok (m, none) := by
  have hpar := frame_par q hown
  have hr0 := frame_r q hown
  have hr1 : ((frameOf q.c o [] [] [q.rL]).set "_r" (encR none)).get? "_r" = some (encR none) := by
    rw [Env.get?_set_self, hr0]; rfl
  obtain ⟨m', hc, rfl⟩ := callAt_none (P := fun m' => m' = m) hlk (delete_frame q hown hr) (delete_body q) (by
    refine ex_cons (x_set_var hr0 (ev_pq hpar hr)) ?_
    refine ex_when ((ev_ne_null hr1 q.t).trans rfl) ?_
    exact ex_nil ⟨rfl, rfl⟩)
  exact hc

/-- **`Delete`, a value in block `b`** (live, not the owner's own): the
block freed, the owner's pointer `NULL`. -/
theorem delete_some (hlk : lookupFun p (q.c.fn "Delete") = .ok (deleteDef q))
    {m : Mem} {o : Path} (hown : OwnerAt q.c o) {b : Nat} (hr : rdP m o q.c.fld = some (encR (some b)))
    {w : Value} (hb : m.hp.get? b = some w) (hob : o.root ≠ .blk b) (d : Nat) :
    callAt p d m (q.c.fn "Delete") (argsV q.c o) = .ok (wrP (freeM m b) o q.c.fld .null, none) := by
  have hpar := frame_par q hown
  have hr0 := frame_r q hown
  have hr1 : ((frameOf q.c o [] [] [q.rL]).set "_r" (encR (some b))).get? "_r" = some (encR (some b)) := by
    rw [Env.get?_set_self, hr0]; rfl
  have hp1 : ((frameOf q.c o [] [] [q.rL]).set "_r" (encR (some b))).get? "parent" = some (.ptr o) := by
    rw [Env.get?_set_ne _ (by decide), hpar]
  have hrf : rdP (freeM m b) o q.c.fld = some (encR (some b)) := by
    simp only [rdP] at hr ⊢; rw [readMem_free_ne (by simpa [fldPath] using hob), hr]
  obtain ⟨m', hc, rfl⟩ := callAt_none (P := fun m' => m' = wrP (freeM m b) o q.c.fld .null)
    hlk (delete_frame q hown hr) (delete_body q) (by
    refine ex_cons (x_set_var hr0 (ev_pq hpar hr)) ?_
    refine ex_when ((ev_ne_null hr1 q.t).trans rfl) ?_
    simp only [if_true, List.cons_append, List.nil_append]
    refine ex_cons (x_free hr1 hb) ?_
    refine ex_cons (x_set_pq hp1 hrf rfl) ?_
    exact ex_nil ⟨rfl, rfl⟩)
  exact hc

end Amcc.Gen.Delptr
