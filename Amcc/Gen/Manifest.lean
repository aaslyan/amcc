import Lean
import Amcc.Gen.Statements
import Amcc.Gen.LlistProof
import Amcc.Gen.RbtreeRest
import Amcc.Gen.ThashRest
import Amcc.Gen.OhashProof
import Amcc.Gen.BheapSet
import Amcc.Gen.TpoolProof
import Amcc.Gen.DeleteProof
import Amcc.Gen.XrefProof
import Amcc.Gen.TaryShift
import Amcc.Gen.TaryCopy
import Amcc.Gen.TarySpan
import Amcc.Gen.LaryAlloc
import Amcc.Gen.InlaryVarProof
import Amcc.Gen.PtraryProof
import Amcc.Gen.PtraryHIns
import Amcc.Gen.PtrIx
import Amcc.Gen.BitfldProof
import Amcc.Gen.CharsetProof
import Amcc.Gen.BitsetProof
import Amcc.Gen.BitcursProof
import Amcc.Gen.SmallstrStrptr
import Amcc.Gen.VarlenProof
import Amcc.Gen.FbufProof
import Amcc.Gen.AliasProof
import Amcc.Gen.DelptrProof
import Amcc.Gen.CascdelProof
import Amcc.Gen.CascdelBheap
import Amcc.Gen.BitLibProof
import Amcc.Gen.LruProof
import Amcc.Gen.WinmmProof
import Amcc.Gen.WheelProof
import Amcc.Gen.RangemapProof
import Amcc.Gen.UfindProof
import Amcc.View.Read
import Amcc.View.SpanLib
import Amcc.View.AryMaybe
import Amcc.View.IxMaybe

/-!
# Container capability & theorem manifest (`Amcc.Gen.Manifest`, card `manifest`)

Machine-readable catalog of every public operation AMCC generates, together with:
- its abstract model family (`ModelKind`), so a higher-level client can match
  containers that share semantics (e.g. `Thash`, `Thash(open)`, `Rbtree`) without
  hard-coding container names;
- its operation `Kind`, declared `Cost` class, schema requirement, trap condition,
  and whether it is an `IxSpec` (`xref : Bool`);
- the exact Lean theorem names of its `callSpec` and (when present) `viewRule`.

**Declared vs. proved:**
- `callSpec` and `viewRule` are Lean-checked at compile time: every name is resolved
  via `` ``Name `` and verified by `#check_manifest_theorems` to be a `.thmInfo`
  (a proved theorem in the Lean environment). A renamed or removed theorem fails
  the build.
- `manifest_complete` is proved by `decide` against `Statements.lean`'s op tables.
- `cost` is **declared, not proved**: AMCC proves functional correctness, not time
  complexity.
-/

namespace Amcc.Gen.Manifest

open Lean Elab Command

/-- Coarse operation category for client synthesis and capability matching. -/
inductive Kind where
  | read | insert | remove | update | scan | admin
  deriving DecidableEq, Repr, Inhabited

def Kind.name : Kind → String
  | .read   => "read"
  | .insert => "insert"
  | .remove => "remove"
  | .update => "update"
  | .scan   => "scan"
  | .admin  => "admin"

/-- Declared complexity class (**declared, not proved**). -/
inductive Cost where
  | const | height | linear | amortConst
  deriving DecidableEq, Repr, Inhabited

def Cost.name : Cost → String
  | .const      => "const"
  | .height     => "height"
  | .linear     => "linear"
  | .amortConst => "amortConst"

/-- Shared abstract model family so distinct containers offering the same
semantics advertise a common model. -/
inductive ModelKind where
  | set
  | uniqueByKey
  | sortedByKey
  | sequence
  | multisetByPriority
  | bits
  | partition
  | runs
  | value
  | pool
  | ring
  | rangeMap
  | windowMinMax
  | timingWheel
  deriving DecidableEq, Repr, Inhabited

def ModelKind.name : ModelKind → String
  | .set                => "set"
  | .uniqueByKey        => "uniqueByKey"
  | .sortedByKey        => "sortedByKey"
  | .sequence           => "sequence"
  | .multisetByPriority => "multisetByPriority"
  | .bits               => "bits"
  | .partition          => "partition"
  | .runs               => "runs"
  | .value              => "value"
  | .pool               => "pool"
  | .ring               => "ring"
  | .rangeMap           => "rangeMap"
  | .windowMinMax       => "windowMinMax"
  | .timingWheel        => "timingWheel"

/-- One public generated function and its verified specification. -/
structure Entry where
  construct : String
  op        : String
  kind      : Kind
  model     : ModelKind
  meaning   : String
  callSpec  : Name
  viewRule  : Option Name := none
  requires  : String
  mayTrap   : String
  cost      : Cost
  xref      : Bool
  deriving DecidableEq, Repr

private def mkE (c op : String) (k : Kind) (m : ModelKind) (mean : String)
    (spec : Name) (vr : Option Name) (req trap : String) (cost : Cost) (xr : Bool) : Entry :=
  { construct := c, op := op, kind := k, model := m, meaning := mean
  , callSpec := spec, viewRule := vr, requires := req, mayTrap := trap, cost := cost, xref := xr }

/-- Every public generated operation across AMCC's core reftypes and extensions. -/
def manifest : List Entry :=
  -- Llist (intrusive doubly-linked list, FIFO sequence)
  [ mkE "Llist" "Insert" .insert .sequence "qs ++ [q]" ``Amcc.Gen.Llist.rep_insert none
      "dmmeta.llist havetail:Y havecount:Y; record arg" "never" .const true
  , mkE "Llist" "Remove" .remove .sequence "qs.erase q" ``Amcc.Gen.Llist.rep_remove none
      "dmmeta.llist havetail:Y havecount:Y; record arg" "never" .const true
  , mkE "Llist" "First" .read .sequence "qs.head?" ``Amcc.Gen.Llist.rep_first (some ``Amcc.View.llist_first)
      "dmmeta.llist; record arg" "never" .const true
  , mkE "Llist" "Last" .read .sequence "qs.getLast?" ``Amcc.Gen.Llist.rep_last none
      "dmmeta.llist havetail:Y; record arg" "never" .const true
  , mkE "Llist" "qLast" .read .sequence "qs.getLast?" ``Amcc.Gen.Llist.rep_qLast none
      "dmmeta.llist havetail:Y; record arg" "never" .const true
  , mkE "Llist" "Next" .scan .sequence "nextAfter qs q" ``Amcc.Gen.Llist.rep_next (some ``Amcc.View.llist_next)
      "dmmeta.llist; record arg" "never" .const true
  , mkE "Llist" "Prev" .scan .sequence "prevB none qs q" ``Amcc.Gen.Llist.rep_prev none
      "dmmeta.llist; record arg" "never" .const true
  , mkE "Llist" "RemoveFirst" .remove .sequence "(qs.head?, qs.tail)" ``Amcc.Gen.Llist.rep_removeFirst none
      "dmmeta.llist; record arg" "never" .const true
  , mkE "Llist" "InLlistQ" .read .sequence "decide (q ∈ qs)" ``Amcc.Gen.Llist.rep_inQ none
      "dmmeta.llist; record arg" "never" .const true
  , mkE "Llist" "N" .read .sequence "qs.length" ``Amcc.Gen.Llist.rep_n none
      "dmmeta.llist havecount:Y; record arg" "never" .const true
  , mkE "Llist" "EmptyQ" .read .sequence "qs.isEmpty" ``Amcc.Gen.Llist.rep_emptyQ none
      "dmmeta.llist; record arg" "never" .const true
  , mkE "Llist" "RemoveAll" .remove .sequence "[]" ``Amcc.Gen.Llist.rep_removeAll none
      "dmmeta.llist; record arg" "never" .linear true

  -- Rbtree (intrusive threaded red-black tree, sorted by key)
  , mkE "Rbtree" "Insert" .insert .sortedByKey "insertBy key true q zs" ``Amcc.Gen.Rbtree.rep_insert none
      "dmmeta.sortfld (u8|u32|u64); record arg" "never" .height true
  , mkE "Rbtree" "Remove" .remove .sortedByKey "zs.erase q" ``Amcc.Gen.Rbtree.rep_remove none
      "dmmeta.sortfld (u8|u32|u64); record arg" "never" .height true
  , mkE "Rbtree" "First" .read .sortedByKey "zs.head?" ``Amcc.Gen.Rbtree.rep_first (some ``Amcc.View.rbtree_first)
      "dmmeta.sortfld (u8|u32|u64); record arg" "never" .const true
  , mkE "Rbtree" "Last" .read .sortedByKey "zs.getLast?" ``Amcc.Gen.Rbtree.rep_last (some ``Amcc.View.rbtree_last)
      "dmmeta.sortfld (u8|u32|u64); record arg" "never" .const true
  , mkE "Rbtree" "Next" .scan .sortedByKey "nextAfter zs q" ``Amcc.Gen.Rbtree.rep_next (some ``Amcc.View.rbtree_next)
      "dmmeta.sortfld (u8|u32|u64); record arg" "never" .const true
  , mkE "Rbtree" "Prev" .scan .sortedByKey "prevB none zs q" ``Amcc.Gen.Rbtree.rep_prev (some ``Amcc.View.rbtree_prev)
      "dmmeta.sortfld (u8|u32|u64); record arg" "never" .const true
  , mkE "Rbtree" "InTreeQ" .read .sortedByKey "decide (q ∈ zs)" ``Amcc.Gen.Rbtree.rep_inTreeQ none
      "dmmeta.sortfld (u8|u32|u64); record arg" "never" .const true
  , mkE "Rbtree" "N" .read .sortedByKey "zs.length" ``Amcc.Gen.Rbtree.rep_n (some ``Amcc.View.rbtree_n)
      "dmmeta.sortfld (u8|u32|u64); record arg" "never" .const true
  , mkE "Rbtree" "EmptyQ" .read .sortedByKey "zs.isEmpty" ``Amcc.Gen.Rbtree.rep_emptyQ none
      "dmmeta.sortfld (u8|u32|u64); record arg" "never" .const true
  , mkE "Rbtree" "FirstGe" .read .sortedByKey "zs.find? (k ≤ key ·)" ``Amcc.Gen.Rbtree.rep_firstGe (some ``Amcc.View.rbtree_firstGe)
      "dmmeta.sortfld (u8|u32|u64); record arg" "never" .height true
  , mkE "Rbtree" "Find" .read .sortedByKey "zs.find? (key · == k)" ``Amcc.Gen.Rbtree.rep_find (some ``Amcc.View.rbtree_find)
      "dmmeta.sortfld (u8|u32|u64); record arg" "never" .height true
  , mkE "Rbtree" "ElemLt" .read .sortedByKey "decide (key a < key b)" ``Amcc.Gen.Rbtree.rep_elemLt none
      "dmmeta.sortfld (u8|u32|u64); record arg" "never" .const true
  , mkE "Rbtree" "RemoveFirst" .remove .sortedByKey "(zs.head?, zs.tail)" ``Amcc.Gen.Rbtree.rep_removeFirst none
      "dmmeta.sortfld (u8|u32|u64); record arg" "never" .height true
  , mkE "Rbtree" "LastLt" .read .sortedByKey "(zs.filter (key · < k)).getLast?" ``Amcc.Gen.Rbtree.rep_lastLt (some ``Amcc.View.rbtree_lastLt)
      "dmmeta.sortfld (u8|u32|u64); record arg" "never" .height true
  , mkE "Rbtree" "RemoveAll" .remove .sortedByKey "[]" ``Amcc.Gen.Rbtree.rep_removeAll none
      "dmmeta.sortfld (u8|u32|u64); record arg" "never" .linear true

  -- Bheap (intrusive binary min-heap, multiset by priority)
  , mkE "Bheap" "Reserve" .admin .multisetByPriority "cap ≥ n + k (keeps ms)" ``Amcc.Gen.BheapC.Bh.reserve_spec none
      "dmmeta.sortfld (u8|u32|u64); record arg" "on allocator refusal" .linear true
  , mkE "Bheap" "AbsReserveMaybe" .admin .multisetByPriority "cap ≥ n (keeps ms), or false and nothing changed" ``Amcc.Gen.BheapC.Bh.absReserveMaybe_spec (some ``Amcc.View.bheap_absReserveMaybe_callAt)
      "dmmeta.sortfld (u8|u32|u64); record arg" "never" .linear true
  , mkE "Bheap" "Release" .admin .multisetByPriority "free backing block when empty (max := 0)" ``Amcc.Gen.BheapC.Bh.release_spec (some ``Amcc.View.bheap_release_callAt)
      "dmmeta.sortfld (u8|u32|u64); record arg" "never" .const true
  , mkE "Bheap" "Upheap" .admin .multisetByPriority "restore heap upward from i" ``Amcc.Gen.BheapC.Bh.upheap_spec none
      "dmmeta.sortfld (u8|u32|u64); record arg" "never" .height true
  , mkE "Bheap" "Downheap" .admin .multisetByPriority "restore heap downward from i" ``Amcc.Gen.BheapC.Bh.downheap_spec none
      "dmmeta.sortfld (u8|u32|u64); record arg" "never" .height true
  , mkE "Bheap" "Insert" .insert .multisetByPriority "q :: ms" ``Amcc.Gen.BheapC.Bh.insert_spec none
      "dmmeta.sortfld (u8|u32|u64); record arg" "on growth refusal (never if reserved)" .height true
  , mkE "Bheap" "Remove" .remove .multisetByPriority "ms.erase q" ``Amcc.Gen.BheapC.Bh.remove_spec none
      "dmmeta.sortfld (u8|u32|u64); record arg" "never" .height true
  , mkE "Bheap" "First" .read .multisetByPriority "argMin key ms" ``Amcc.Gen.BheapC.Bh.first_spec (some ``Amcc.View.bheap_first)
      "dmmeta.sortfld (u8|u32|u64); record arg" "never" .const true
  , mkE "Bheap" "RemoveFirst" .remove .multisetByPriority "(argMin key ms, erase min)" ``Amcc.Gen.BheapC.Bh.removeFirst_spec none
      "dmmeta.sortfld (u8|u32|u64); record arg" "never" .height true
  , mkE "Bheap" "InBheapQ" .read .multisetByPriority "decide (q ∈ ms)" ``Amcc.Gen.BheapC.Bh.inBheapQ_spec none
      "dmmeta.sortfld (u8|u32|u64); record arg" "never" .const true
  , mkE "Bheap" "N" .read .multisetByPriority "ms.length" ``Amcc.Gen.BheapC.Bh.n_spec none
      "dmmeta.sortfld (u8|u32|u64); record arg" "never" .const true
  , mkE "Bheap" "ElemLt" .read .multisetByPriority "decide (key a < key b)" ``Amcc.Gen.BheapC.Bh.elemLt_spec none
      "dmmeta.sortfld (u8|u32|u64); record arg" "never" .const true
  , mkE "Bheap" "ElemLtval" .read .multisetByPriority "decide (key a < v)" ``Amcc.Gen.BheapC.Bh.elemLtval_spec none
      "dmmeta.sortfld (u8|u32|u64); record arg" "never" .const true
  , mkE "Bheap" "EmptyQ" .read .multisetByPriority "ms.isEmpty" ``Amcc.Gen.BheapC.Bh.emptyQ_spec none
      "dmmeta.sortfld (u8|u32|u64); record arg" "never" .const true
  , mkE "Bheap" "RemoveAll" .remove .multisetByPriority "[]" ``Amcc.Gen.BheapC.Bh.removeAll_spec none
      "dmmeta.sortfld (u8|u32|u64); record arg" "never" .linear true
  , mkE "Bheap" "Reheap" .update .multisetByPriority "re-establish heap after key change" ``Amcc.Gen.BheapC.Bh.reheap_in none
      "dmmeta.sortfld (u8|u32|u64); record arg" "on growth refusal if inserting" .height true
  , mkE "Bheap" "ReheapFirst" .update .multisetByPriority "re-establish heap after root key change" ``Amcc.Gen.BheapC.Bh.reheapFirst_spec none
      "dmmeta.sortfld (u8|u32|u64); record arg" "never" .height true
  , mkE "Bheap" "Set" .update .multisetByPriority "set key to v and reheap/insert/remove" ``Amcc.Gen.BheapC.Bh.set_in none
      "dmmeta.sortfld (u8|u32|u64); record arg" "on growth refusal if inserting" .height true
  , mkE "Bheap" "SetIfBetter" .update .multisetByPriority "set key to v if better than current" ``Amcc.Gen.BheapC.Bh.setIfBetter_in none
      "dmmeta.sortfld (u8|u32|u64); record arg" "on growth refusal if inserting" .height true
  , mkE "Bheap" "Dealloc" .admin .multisetByPriority "[] and free backing array" ``Amcc.Gen.BheapC.Bh.dealloc_spec none
      "dmmeta.sortfld (u8|u32|u64); record arg" "never" .linear true

  -- Thash (chained hash table, unique or non-unique by scalar/string key)
  , mkE "Thash" "Hash" .read .uniqueByKey "hashV k" ``Amcc.Gen.ThashC.hash_call none
      "dmmeta.thash (scalar or rpascal Smallstr key)" "never" .const true
  , mkE "Thash" "AbsReserve" .admin .uniqueByKey "buckets ≥ n (keeps rs)" ``Amcc.Gen.ThashC.Th.absReserve_spec none
      "dmmeta.thash; record arg" "on allocator refusal" .linear true
  , mkE "Thash" "Reserve" .admin .uniqueByKey "buckets ≥ |rs| + k (keeps rs)" ``Amcc.Gen.ThashC.Th.reserve_spec none
      "dmmeta.thash; record arg" "on allocator refusal" .linear true
  , mkE "Thash" "AbsReserveMaybe" .admin .uniqueByKey "buckets ≥ n (keeps rs), or false and nothing changed" ``Amcc.Gen.ThashC.Th.absReserveMaybe_spec (some ``Amcc.View.thash_absReserveMaybe_callAt)
      "dmmeta.thash; record arg" "never" .linear true
  , mkE "Thash" "Release" .admin .uniqueByKey "free bucket array when empty (buckets_n := 0)" ``Amcc.Gen.ThashC.Th.release_spec (some ``Amcc.View.thash_release_callAt)
      "dmmeta.thash; record arg" "never" .const true
  , mkE "Thash" "InsertMaybe" .insert .uniqueByKey "if key absent then (true, q :: rs) else (false, rs)" ``Amcc.Gen.ThashC.Th.insertMaybe_spec none
      "dmmeta.thash; record arg" "on growth refusal (never if reserved)" .amortConst true
  , mkE "Thash" "Find" .read .uniqueByKey "rs.find? (key · == k)" ``Amcc.Gen.ThashC.Th.find_spec (some ``Amcc.View.thash_find_nu)
      "dmmeta.thash; record arg" "never" .amortConst true
  , mkE "Thash" "Remove" .remove .uniqueByKey "rs.erase q" ``Amcc.Gen.ThashC.Th.remove_spec none
      "dmmeta.thash; record arg" "never" .amortConst true
  , mkE "Thash" "N" .read .uniqueByKey "rs.length" ``Amcc.Gen.ThashC.Th.n_spec none
      "dmmeta.thash; record arg" "never" .const true
  , mkE "Thash" "InHashQ" .read .uniqueByKey "decide (q ∈ rs)" ``Amcc.Gen.ThashC.Th.inHashQ_spec none
      "dmmeta.thash; record arg" "never" .const true
  , mkE "Thash" "EmptyQ" .read .uniqueByKey "rs.isEmpty" ``Amcc.Gen.ThashC.Th.emptyQ_spec none
      "dmmeta.thash; record arg" "never" .const true
  , mkE "Thash" "FindX" .read .uniqueByKey "find k or trap" ``Amcc.Gen.ThashC.Th.findX_spec none
      "dmmeta.thash; record arg" "if key absent" .amortConst true
  , mkE "Thash" "FindRemove" .remove .uniqueByKey "(find k, erase found)" ``Amcc.Gen.ThashC.Th.findRemove_spec none
      "dmmeta.thash; record arg" "never" .amortConst true

  -- Thash(open) (open-addressed linear-probing hash table with backward-shift delete)
  , mkE "Thash(open)" "Hash" .read .uniqueByKey "hashV k" ``Amcc.Gen.ThashC.hash_call none
      "dmmeta.thash open:Y unique:Y (u8|u32|u64)" "never" .const true
  , mkE "Thash(open)" "AbsReserve" .admin .uniqueByKey "slots ≥ 2 * n (keeps rs)" ``Amcc.Gen.OhashC.Oh.absReserve_spec none
      "dmmeta.thash open:Y unique:Y" "on allocator refusal" .linear true
  , mkE "Thash(open)" "Reserve" .admin .uniqueByKey "slots ≥ 2 * (|rs| + k) (keeps rs)" ``Amcc.Gen.OhashC.Oh.reserve_spec none
      "dmmeta.thash open:Y unique:Y" "on allocator refusal" .linear true
  , mkE "Thash(open)" "AbsReserveMaybe" .admin .uniqueByKey "slots ≥ 2 * n (keeps rs), or false and nothing changed" ``Amcc.Gen.OhashC.Oh.absReserveMaybe_spec (some ``Amcc.View.ohash_absReserveMaybe_callAt)
      "dmmeta.thash open:Y unique:Y" "never" .linear true
  , mkE "Thash(open)" "Release" .admin .uniqueByKey "free slot array when empty (slots_n := 0)" ``Amcc.Gen.OhashC.Oh.release_spec (some ``Amcc.View.ohash_release_callAt)
      "dmmeta.thash open:Y unique:Y" "never" .const true
  , mkE "Thash(open)" "InsertMaybe" .insert .uniqueByKey "if key absent then (true, q :: rs) else (false, rs)" ``Amcc.Gen.OhashC.Oh.insertMaybe_spec none
      "dmmeta.thash open:Y unique:Y" "on growth refusal (never if reserved)" .amortConst true
  , mkE "Thash(open)" "Find" .read .uniqueByKey "rs.find? (key · == k)" ``Amcc.Gen.OhashC.Oh.find_spec (some ``Amcc.View.ohash_find)
      "dmmeta.thash open:Y unique:Y" "never" .amortConst true
  , mkE "Thash(open)" "Remove" .remove .uniqueByKey "rs.erase q (backward shift)" ``Amcc.Gen.OhashC.Oh.remove_spec none
      "dmmeta.thash open:Y unique:Y" "never" .amortConst true
  , mkE "Thash(open)" "N" .read .uniqueByKey "rs.length" ``Amcc.Gen.OhashC.Oh.n_spec none
      "dmmeta.thash open:Y unique:Y" "never" .const true
  , mkE "Thash(open)" "InHashQ" .read .uniqueByKey "decide (q ∈ rs)" ``Amcc.Gen.OhashC.Oh.inHashQ_spec none
      "dmmeta.thash open:Y unique:Y" "never" .const true

  -- Tpool (free-list row allocator with stable addresses)
  , mkE "Tpool" "AllocMaybe" .insert .pool "pop free list or alloc fresh zeroed row, else NULL" ``Amcc.Gen.Tpool.allocMaybe_pop none
      "reftype:Tpool; record arg" "never" .const false
  , mkE "Tpool" "Alloc" .insert .pool "alloc zeroed row or trap on refusal" ``Amcc.Gen.Tpool.alloc_ok none
      "reftype:Tpool; record arg" "on allocator refusal" .const false
  , mkE "Tpool" "Delete" .remove .pool "unxref row and push onto free list" ``Amcc.Gen.Tpool.delete_spec none
      "reftype:Tpool; record arg" "never" .const false
  , mkE "Tpool" "Reserve" .admin .pool "pre-allocate up to n rows onto free list" ``Amcc.Gen.Tpool.reserve_spec none
      "reftype:Tpool; record arg" "never (returns actual count)" .linear false

  -- Tary (growable contiguous value array)
  , mkE "Tary" "AbsReserve" .admin .sequence "cap ≥ n (keeps xs)" ``Amcc.Gen.Tary.absReserve_spec none
      "reftype:Tary" "on allocator refusal" .linear false
  , mkE "Tary" "Reserve" .admin .sequence "cap ≥ |xs| + k (keeps xs)" ``Amcc.Gen.Tary.reserve_spec none
      "reftype:Tary" "on allocator refusal" .linear false
  , mkE "Tary" "AbsReserveMaybe" .admin .sequence "cap ≥ n (keeps xs), or false and nothing changed" ``Amcc.Gen.Tary.absReserveMaybe_spec (some ``Amcc.View.ary_absReserveMaybe_callAt)
      "reftype:Tary" "never" .linear false
  , mkE "Tary" "Alloc" .insert .sequence "xs ++ [zero]" ``Amcc.Gen.Tary.alloc_spec none
      "reftype:Tary" "on growth refusal (never if reserved)" .amortConst false
  , mkE "Tary" "N" .read .sequence "xs.length" ``Amcc.Gen.Tary.n_spec none
      "reftype:Tary" "never" .const false
  , mkE "Tary" "qFind" .read .sequence "xs[i]" ``Amcc.Gen.Tary.qFind_spec none
      "reftype:Tary" "on i ≥ |xs|" .const false
  , mkE "Tary" "Find" .read .sequence "xs[i]?" ``Amcc.Gen.Tary.find_spec none
      "reftype:Tary" "never" .const false
  , mkE "Tary" "RemoveAll" .remove .sequence "[]" ``Amcc.Gen.Tary.removeAll_spec none
      "reftype:Tary" "never" .const false
  , mkE "Tary" "Release" .remove .sequence "[] and free backing block (max := 0)" ``Amcc.Gen.Tary.release_spec none
      "reftype:Tary" "never" .const false
  , mkE "Tary" "EmptyQ" .read .sequence "xs.isEmpty" ``Amcc.Gen.Tary.emptyQ_spec none
      "reftype:Tary" "never" .const false
  , mkE "Tary" "Max" .read .sequence "cap" ``Amcc.Gen.Tary.max_spec none
      "reftype:Tary" "never" .const false
  , mkE "Tary" "Last" .read .sequence "xs.getLast?" ``Amcc.Gen.Tary.last_spec none
      "reftype:Tary" "never" .const false
  , mkE "Tary" "qLast" .read .sequence "xs.getLast" ``Amcc.Gen.Tary.qLast_spec none
      "reftype:Tary" "on empty" .const false
  , mkE "Tary" "RemoveLast" .remove .sequence "xs.dropLast" ``Amcc.Gen.Tary.removeLast_spec none
      "reftype:Tary" "never" .const false
  , mkE "Tary" "Remove" .remove .sequence "xs.eraseIdx i" ``Amcc.Gen.Tary.remove_spec none
      "reftype:Tary" "never" .linear false
  , mkE "Tary" "AllocN" .insert .sequence "xs ++ replicate k zero" ``Amcc.Gen.Tary.allocN_spec none
      "reftype:Tary" "on growth refusal" .linear false
  , mkE "Tary" "AllocNVal" .insert .sequence "xs ++ replicate k v" ``Amcc.Gen.Tary.allocNVal_spec none
      "reftype:Tary" "on growth refusal" .linear false
  , mkE "Tary" "AllocNAt" .insert .sequence "insert k zeros at i" ``Amcc.Gen.Tary.allocNAt_spec none
      "reftype:Tary" "on growth refusal" .linear false
  , mkE "Tary" "AllocAt" .insert .sequence "insert zero at i" ``Amcc.Gen.Tary.allocAt_spec none
      "reftype:Tary" "on growth refusal" .linear false
  , mkE "Tary" "Setary" .update .sequence "replace with copy of rhs" ``Amcc.Gen.Tary.setary_spec none
      "reftype:Tary (row-owned)" "on growth refusal" .linear false
  , mkE "Tary" "Getary" .read .sequence "byte/elem span over xs" ``Amcc.Gen.Tary.getary_spec none
      "reftype:Tary (scalar elem)" "never" .const false
  , mkE "Tary" "Addary" .insert .sequence "xs ++ span" ``Amcc.Gen.Tary.addary_spec none
      "reftype:Tary (scalar elem)" "on growth refusal" .linear false
  , mkE "Tary" "Insary" .insert .sequence "insert span at i" ``Amcc.Gen.Tary.insary_spec none
      "reftype:Tary (scalar elem)" "on growth refusal" .linear false
  , mkE "Tary" "Setary2" .update .sequence "replace with span" ``Amcc.Gen.Tary.setary2_spec none
      "reftype:Tary (row-owned scalar elem)" "on growth refusal" .linear false

  -- Lary (level-array pool with stable element addresses)
  , mkE "Lary" "N" .read .pool "xs.length" ``Amcc.Gen.Lary.n_spec none
      "reftype:Lary" "never" .const false
  , mkE "Lary" "EmptyQ" .read .pool "xs.isEmpty" ``Amcc.Gen.Lary.emptyQ_spec none
      "reftype:Lary" "never" .const false
  , mkE "Lary" "qFind" .read .pool "xs[i]" ``Amcc.Gen.Lary.qFind_spec none
      "reftype:Lary" "on i ≥ |xs|" .const false
  , mkE "Lary" "Find" .read .pool "xs[i]?" ``Amcc.Gen.Lary.find_spec none
      "reftype:Lary" "never" .const false
  , mkE "Lary" "Last" .read .pool "xs.getLast?" ``Amcc.Gen.Lary.last_spec none
      "reftype:Lary" "never" .const false
  , mkE "Lary" "AllocMem" .insert .pool "alloc next stable slot or NULL" ``Amcc.Gen.Lary.allocMem_spec none
      "reftype:Lary" "never" .const false
  , mkE "Lary" "AllocMaybe" .insert .pool "alloc zeroed stable row or NULL" ``Amcc.Gen.Lary.allocMaybe_spec none
      "reftype:Lary" "never" .const false
  , mkE "Lary" "Alloc" .insert .pool "alloc zeroed stable row or trap" ``Amcc.Gen.Lary.alloc_spec none
      "reftype:Lary" "on allocator refusal" .const false
  , mkE "Lary" "RemoveLast" .remove .pool "unxref and pop last slot" ``Amcc.Gen.Lary.removeLast_spec none
      "reftype:Lary" "never" .const false
  , mkE "Lary" "RemoveAll" .remove .pool "unxref and clear all slots" ``Amcc.Gen.Lary.removeAll_spec none
      "reftype:Lary" "never" .linear false

  -- Inlary (fixed-size inline array)
  , mkE "Inlary" "Find" .read .sequence "if i < max then some xs[i] else none" ``Amcc.Gen.Inlary.find_spec none
      "dmmeta.inlary min=max>0; record arg" "never" .const false
  , mkE "Inlary" "qFind" .read .sequence "xs[i]" ``Amcc.Gen.Inlary.qFind_spec none
      "dmmeta.inlary min=max>0; record arg" "on i ≥ max" .const false
  , mkE "Inlary" "N" .read .sequence "max" ``Amcc.Gen.Inlary.n_spec none
      "dmmeta.inlary min=max>0; record arg" "never" .const false
  , mkE "Inlary" "Max" .read .sequence "max" ``Amcc.Gen.Inlary.max_spec none
      "dmmeta.inlary min=max>0; record arg" "never" .const false

  -- Inlary(counted) (bounded inline pool, min < max)
  , mkE "Inlary(counted)" "Max" .read .pool "max" ``Amcc.Gen.Inlary.max_spec none
      "dmmeta.inlary min < max; record arg" "never" .const false
  , mkE "Inlary(counted)" "N" .read .pool "xs.length" ``Amcc.Gen.Inlary.nV_spec none
      "dmmeta.inlary min < max; record arg" "never" .const false
  , mkE "Inlary(counted)" "EmptyQ" .read .pool "xs.isEmpty" ``Amcc.Gen.Inlary.emptyQ_spec none
      "dmmeta.inlary min < max; record arg" "never" .const false
  , mkE "Inlary(counted)" "Find" .read .pool "xs[i]?" ``Amcc.Gen.Inlary.findV_spec none
      "dmmeta.inlary min < max; record arg" "never" .const false
  , mkE "Inlary(counted)" "qFind" .read .pool "xs[i]" ``Amcc.Gen.Inlary.qFind_spec none
      "dmmeta.inlary min < max; record arg" "on i ≥ |xs|" .const false
  , mkE "Inlary(counted)" "AllocMem" .insert .pool "if |xs| < max then next slot else NULL" ``Amcc.Gen.Inlary.allocMem_spec none
      "dmmeta.inlary min < max; record arg" "never" .const false
  , mkE "Inlary(counted)" "AllocMaybe" .insert .pool "if |xs| < max then zeroed slot else NULL" ``Amcc.Gen.Inlary.allocMaybe_spec none
      "dmmeta.inlary min < max; record arg" "never" .const false
  , mkE "Inlary(counted)" "Alloc" .insert .pool "zeroed slot or trap if full" ``Amcc.Gen.Inlary.alloc_spec none
      "dmmeta.inlary min < max; record arg" "when |xs| = max" .const false
  , mkE "Inlary(counted)" "RemoveLast" .remove .pool "unxref and pop last" ``Amcc.Gen.Inlary.removeLast_spec none
      "dmmeta.inlary min < max; record arg" "never" .const false
  , mkE "Inlary(counted)" "RemoveAll" .remove .pool "unxref and clear all" ``Amcc.Gen.Inlary.removeAll_spec none
      "dmmeta.inlary min < max; record arg" "never" .linear false
  , mkE "Inlary(counted)" "rowid_Get" .read .pool "index i of inline element" ``Amcc.Gen.Inlary.rowidGet_spec none
      "dmmeta.inlary min < max; record arg" "never" .const false

  -- Ptrary (growable pointer array)
  , mkE "Ptrary" "Reserve" .admin .sequence "cap ≥ |xs| + k" ``Amcc.Gen.PtraryC.Pa.reserve_spec none
      "dmmeta.ptrary; record arg" "on allocator refusal" .linear true
  , mkE "Ptrary" "Insert" .insert .sequence "xs ++ [q]" ``Amcc.Gen.PtraryC.Pa.insert_spec none
      "dmmeta.ptrary; record arg" "on growth refusal (never if reserved)" .amortConst true
  , mkE "Ptrary" "InsertMaybe" .insert .sequence "if q ∉ xs then (true, xs ++ [q]) else (false, xs)" ``Amcc.Gen.PtraryC.Pa.insertMaybe_spec none
      "dmmeta.ptrary unique:Y; record arg" "on growth refusal" .amortConst true
  , mkE "Ptrary" "ScanInsertMaybe" .insert .sequence "linear scan dedup + append" ``Amcc.Gen.PtraryC.Pa.scanInsertMaybe_spec none
      "dmmeta.ptrary unique:N; record arg" "on growth refusal" .linear false
  , mkE "Ptrary" "Remove" .remove .sequence "xs.erase q" ``Amcc.Gen.PtraryC.Pa.remove_spec none
      "dmmeta.ptrary; record arg" "never" .linear true
  , mkE "Ptrary" "RemoveAll" .remove .sequence "[]" ``Amcc.Gen.PtraryC.Pa.removeAll_spec none
      "dmmeta.ptrary; record arg" "never" .linear true
  , mkE "Ptrary" "Find" .read .sequence "xs[i]?" ``Amcc.Gen.PtraryC.Pa.find_spec none
      "dmmeta.ptrary; record arg" "never" .const true
  , mkE "Ptrary" "qFind" .read .sequence "xs[i]" ``Amcc.Gen.PtraryC.Pa.qFind_spec none
      "dmmeta.ptrary; record arg" "on i ≥ |xs|" .const true
  , mkE "Ptrary" "qLast" .read .sequence "xs.getLast" ``Amcc.Gen.PtraryC.Pa.qLast_spec none
      "dmmeta.ptrary; record arg" "on empty" .const true
  , mkE "Ptrary" "N" .read .sequence "xs.length" ``Amcc.Gen.PtraryC.Pa.n_spec none
      "dmmeta.ptrary; record arg" "never" .const true
  , mkE "Ptrary" "EmptyQ" .read .sequence "xs.isEmpty" ``Amcc.Gen.PtraryC.Pa.emptyQ_spec none
      "dmmeta.ptrary; record arg" "never" .const true
  , mkE "Ptrary" "InAryQ" .read .sequence "decide (q ∈ xs)" ``Amcc.Gen.PtraryC.Pa.inAryQ_spec none
      "dmmeta.ptrary unique:Y; record arg" "never" .const true

  -- Ptrary(heap) (O(1) swap-remove pointer set with index-in-row)
  , mkE "Ptrary(heap)" "Reserve" .admin .set "cap ≥ |xs| + k" ``Amcc.Gen.PtraryC.Ph.reserve_spec none
      "dmmeta.ptrary unique:Y heaplike:Y" "on allocator refusal" .linear true
  , mkE "Ptrary(heap)" "Insert" .insert .set "xs ++ [q] (with idx in row)" ``Amcc.Gen.PtraryC.Ph.insert_spec none
      "dmmeta.ptrary unique:Y heaplike:Y" "on growth refusal" .amortConst true
  , mkE "Ptrary(heap)" "InsertMaybe" .insert .set "if q ∉ xs then (true, xs ++ [q]) else (false, xs)" ``Amcc.Gen.PtraryC.Ph.insertMaybe_spec none
      "dmmeta.ptrary unique:Y heaplike:Y" "on growth refusal" .amortConst true
  , mkE "Ptrary(heap)" "Remove" .remove .set "O(1) swap-remove q" ``Amcc.Gen.PtraryC.Ph.remove_spec none
      "dmmeta.ptrary unique:Y heaplike:Y" "never" .const true
  , mkE "Ptrary(heap)" "RemoveAll" .remove .set "[]" ``Amcc.Gen.PtraryC.Ph.removeAll_spec none
      "dmmeta.ptrary unique:Y heaplike:Y" "never" .linear true
  , mkE "Ptrary(heap)" "Find" .read .set "xs[i]?" ``Amcc.Gen.PtraryC.Pa.find_spec none
      "dmmeta.ptrary unique:Y heaplike:Y" "never" .const true
  , mkE "Ptrary(heap)" "qFind" .read .set "xs[i]" ``Amcc.Gen.PtraryC.Pa.qFind_spec none
      "dmmeta.ptrary unique:Y heaplike:Y" "on i ≥ |xs|" .const true
  , mkE "Ptrary(heap)" "qLast" .read .set "xs.getLast" ``Amcc.Gen.PtraryC.Pa.qLast_spec none
      "dmmeta.ptrary unique:Y heaplike:Y" "on empty" .const true
  , mkE "Ptrary(heap)" "N" .read .set "xs.length" ``Amcc.Gen.PtraryC.Pa.n_spec none
      "dmmeta.ptrary unique:Y heaplike:Y" "never" .const true
  , mkE "Ptrary(heap)" "EmptyQ" .read .set "xs.isEmpty" ``Amcc.Gen.PtraryC.Pa.emptyQ_spec none
      "dmmeta.ptrary unique:Y heaplike:Y" "never" .const true
  , mkE "Ptrary(heap)" "InAryQ" .read .set "decide (q ∈ xs)" ``Amcc.Gen.PtraryC.Pa.inAryQ_spec none
      "dmmeta.ptrary unique:Y heaplike:Y" "never" .const true
  , mkE "Ptrary(heap)" "First" .read .set "xs.head?" ``Amcc.Gen.PtraryC.Ph.first_spec none
      "dmmeta.ptrary unique:Y heaplike:Y" "never" .const true
  , mkE "Ptrary(heap)" "Last" .read .set "xs.getLast?" ``Amcc.Gen.PtraryC.Ph.last_spec none
      "dmmeta.ptrary unique:Y heaplike:Y" "never" .const true
  , mkE "Ptrary(heap)" "RemoveFirst" .remove .set "(xs.head?, swap-remove head)" ``Amcc.Gen.PtraryC.Ph.removeFirst_spec none
      "dmmeta.ptrary unique:Y heaplike:Y" "never" .const true
  , mkE "Ptrary(heap)" "RemoveLast" .remove .set "(xs.getLast?, xs.dropLast)" ``Amcc.Gen.PtraryC.Ph.removeLast_spec none
      "dmmeta.ptrary unique:Y heaplike:Y" "never" .const true

  -- Ptr (one-row pointer / optional singleton index)
  , mkE "Ptr" "Get" .read .value "cur : Option Path" ``Amcc.Gen.Ptr.get_spec none
      "reftype:Ptr; record arg" "never" .const true
  , mkE "Ptr" "Set" .update .value "some q | none" ``Amcc.Gen.Ptr.set_spec none
      "reftype:Ptr; record arg" "never" .const true
  , mkE "Ptr" "InsertMaybe" .insert .value "if none then (true, some q) else (false, cur)" ``Amcc.Gen.Ptr.insertMaybe_ok none
      "reftype:Ptr with dmmeta.xref" "never" .const true
  , mkE "Ptr" "Remove" .remove .value "if cur = some q then none else cur" ``Amcc.Gen.Ptr.remove_hit none
      "reftype:Ptr with dmmeta.xref" "never" .const true

  -- Bitset (single-word bit set + bitcurs)
  , mkE "Bitset" "N" .read .bits "1" ``Amcc.Gen.Bitset.n_spec none
      "dmmeta.fbitset on u8|u32|u64 Val" "never" .const false
  , mkE "Bitset" "Nbits" .read .bits "word width W" ``Amcc.Gen.Bitset.nbits_spec none
      "dmmeta.fbitset" "never" .const false
  , mkE "Bitset" "qGetBit" .read .bits "word.testBit i" ``Amcc.Gen.Bitset.qGetBit_spec none
      "dmmeta.fbitset" "never" .const false
  , mkE "Bitset" "GetBit" .read .bits "i < W && word.testBit i" ``Amcc.Gen.Bitset.getBit_spec none
      "dmmeta.fbitset" "never" .const false
  , mkE "Bitset" "qSetBit" .insert .bits "word ||| (1 <<< i)" ``Amcc.Gen.Bitset.qSetBit_spec none
      "dmmeta.fbitset" "never" .const false
  , mkE "Bitset" "SetBit" .insert .bits "if i < W then set bit i" ``Amcc.Gen.Bitset.setBit_spec none
      "dmmeta.fbitset" "never" .const false
  , mkE "Bitset" "qClearBit" .remove .bits "word &&& ~~~(1 <<< i)" ``Amcc.Gen.Bitset.qClearBit_spec none
      "dmmeta.fbitset" "never" .const false
  , mkE "Bitset" "ClearBit" .remove .bits "if i < W then clear bit i" ``Amcc.Gen.Bitset.clearBit_spec none
      "dmmeta.fbitset" "never" .const false
  , mkE "Bitset" "qSetBitVal" .update .bits "assign bit i := b" ``Amcc.Gen.Bitset.qSetBitVal_spec none
      "dmmeta.fbitset" "never" .const false
  , mkE "Bitset" "qOrBitVal" .update .bits "or bit i |= b" ``Amcc.Gen.Bitset.qOrBitVal_spec none
      "dmmeta.fbitset" "never" .const false
  , mkE "Bitset" "BitsEmptyQ" .read .bits "word == 0" ``Amcc.Gen.Bitset.bitsEmptyQ_spec none
      "dmmeta.fbitset" "never" .const false
  , mkE "Bitset" "ClearBitsAll" .remove .bits "0" ``Amcc.Gen.Bitset.clearBitsAll_spec none
      "dmmeta.fbitset" "never" .const false
  , mkE "Bitset" "OrBits" .update .bits "word ||| rhs" ``Amcc.Gen.Bitset.orBits_spec none
      "dmmeta.fbitset (row-owned)" "never" .const false
  , mkE "Bitset" "ClearBits" .update .bits "word &&& ~~~rhs" ``Amcc.Gen.Bitset.clearBits_spec none
      "dmmeta.fbitset (row-owned)" "never" .const false
  , mkE "Bitset" "Sum1s" .read .bits "popcount word" ``Amcc.Gen.Bitset.sum1s_spec none
      "dmmeta.fbitset" "never" .const false
  , mkE "Bitset" "Sup" .read .bits "supN word W (0 if empty, else 1 + msb)" ``Amcc.Gen.Bitset.sup_spec none
      "dmmeta.fbitset" "never" .const false
  , mkE "Bitset" "bitcurs_Reset" .scan .bits "first set bit ≥ 0" ``Amcc.Gen.Bitcurs.reset_spec none
      "dmmeta.fbitset" "never" .const false
  , mkE "Bitset" "bitcurs_ValidQ" .scan .bits "bit < W" ``Amcc.Gen.Bitcurs.validQ_spec none
      "dmmeta.fbitset" "never" .const false
  , mkE "Bitset" "bitcurs_Access" .scan .bits "current bit index" ``Amcc.Gen.Bitcurs.access_spec none
      "dmmeta.fbitset" "never" .const false
  , mkE "Bitset" "bitcurs_Next" .scan .bits "next set bit > cur" ``Amcc.Gen.Bitcurs.next_spec none
      "dmmeta.fbitset" "never" .const false

  -- Bitfld, Charset, Alias, Delptr
  , mkE "Bitfld" "Get" .read .bits "(src >>> off) % 2^w" ``Amcc.Gen.Bitfld.get_spec none
      "dmmeta.bitfld on integer Val" "never" .const false
  , mkE "Bitfld" "Set" .update .bits "replace bits [off, off+w)" ``Amcc.Gen.Bitfld.set_spec none
      "dmmeta.bitfld on integer Val" "never" .const false
  , mkE "Charset" "Match" .read .runs "any (lo ≤ ch ≤ hi) in runs" ``Amcc.Gen.Charset.match_spec none
      "dmmeta.charset" "never" .const false
  , mkE "Alias" "Get" .read .value "read aliased source field" ``Amcc.Gen.Alias.get_spec none
      "dmmeta.falias" "never" .const false
  , mkE "Alias" "Set" .update .value "write aliased source field" ``Amcc.Gen.Alias.set_spec none
      "dmmeta.falias" "never" .const false
  , mkE "Alias" "ReadStrptrMaybe" .update .value "parse string into aliased source" ``Amcc.Gen.Alias.readStrptrMaybe_spec none
      "dmmeta.falias on readable source" "never" .linear false
  , mkE "Delptr" "Access" .insert .value "return owned value, lazily allocating if NULL" ``Amcc.Gen.Delptr.access_some none
      "reftype:Delptr" "on allocator refusal when NULL" .const false
  , mkE "Delptr" "Delete" .remove .value "free owned value if non-NULL" ``Amcc.Gen.Delptr.delete_some none
      "reftype:Delptr" "never" .const false

  -- Smallstr (rpascal inline string)
  , mkE "Smallstr" "Init" .admin .sequence "[]" ``Amcc.Gen.Smallstr.init_spec none
      "dmmeta.smallstr strtype:rpascal" "never" .const false
  , mkE "Smallstr" "N" .read .sequence "s.length" ``Amcc.Gen.Smallstr.n_spec none
      "dmmeta.smallstr strtype:rpascal" "never" .const false
  , mkE "Smallstr" "Max" .read .sequence "cap N" ``Amcc.Gen.Smallstr.max_spec none
      "dmmeta.smallstr strtype:rpascal" "never" .const false
  , mkE "Smallstr" "Add" .insert .sequence "if |s| < N then s ++ [c] else s" ``Amcc.Gen.Smallstr.add_spec none
      "dmmeta.smallstr strtype:rpascal" "never" .const false
  , mkE "Smallstr" "Getary" .read .sequence "byte span over s" ``Amcc.Gen.Smallstr.getary_spec none
      "dmmeta.smallstr strtype:rpascal" "never" .const false
  , mkE "Smallstr" "SetStrptr" .update .sequence "s := rhs.take N" ``Amcc.Gen.Smallstr.setStrptr_spec none
      "dmmeta.smallstr strtype:rpascal" "never" .linear false
  , mkE "Smallstr" "AddStrptr" .insert .sequence "s := (s ++ rhs).take N" ``Amcc.Gen.Smallstr.addStrptr_spec none
      "dmmeta.smallstr strtype:rpascal" "never" .linear false

  -- Varlen (bounded variable-length trailing byte array)
  , mkE "Varlen" "Init" .admin .sequence "[]" ``Amcc.Gen.Varlen.init_spec none
      "reftype:Varlen with dmmeta.inlary" "never" .const false
  , mkE "Varlen" "N" .read .sequence "xs.length" ``Amcc.Gen.Varlen.n_spec none
      "reftype:Varlen" "never" .const false
  , mkE "Varlen" "Addr" .read .sequence "pointer to payload" ``Amcc.Gen.Varlen.addr_spec none
      "reftype:Varlen" "never" .const false
  , mkE "Varlen" "Getary" .read .sequence "byte span over xs" ``Amcc.Gen.Varlen.getary_spec none
      "reftype:Varlen" "never" .const false
  , mkE "Varlen" "ReadStrptrMaybe" .update .sequence "if |s| ≤ cap then (true, s) else false" ``Amcc.Gen.Varlen.readStrptr_spec none
      "reftype:Varlen" "never" .linear false

  -- Fbuf (ring/framed byte buffer)
  , mkE "Fbuf" "Init" .admin .ring "[]" ``Amcc.Gen.Fbuf.init_spec none
      "dmmeta.fbuf" "never" .const false
  , mkE "Fbuf" "Max" .read .ring "cap" ``Amcc.Gen.Fbuf.max_spec none
      "dmmeta.fbuf" "never" .const false
  , mkE "Fbuf" "N" .read .ring "buf.length" ``Amcc.Gen.Fbuf.n_spec none
      "dmmeta.fbuf" "never" .const false
  , mkE "Fbuf" "RemoveAll" .remove .ring "[]" ``Amcc.Gen.Fbuf.removeAll_spec none
      "dmmeta.fbuf" "never" .const false
  , mkE "Fbuf" "Shift" .admin .ring "compact buffered bytes to offset 0" ``Amcc.Gen.Fbuf.shift_spec none
      "dmmeta.fbuf" "never" .linear false
  , mkE "Fbuf" "SkipBytes" .remove .ring "buf.drop n" ``Amcc.Gen.Fbuf.skipBytes_spec none
      "dmmeta.fbuf" "never" .const false
  , mkE "Fbuf" "SkipMsg" .remove .ring "drop current framed message" ``Amcc.Gen.Fbuf.skipMsg_spec none
      "dmmeta.fbuf" "never" .const false
  , mkE "Fbuf" "WriteAll" .insert .ring "if fits then (true, buf ++ s) else false" ``Amcc.Gen.Fbuf.writeAll_spec none
      "dmmeta.fbuf" "never" .linear false
  , mkE "Fbuf" "ScanMsg" .scan .ring "locate next message delimiter" ``Amcc.Gen.Fbuf.scanMsg_spec none
      "dmmeta.fbuf (input)" "never" .linear false
  , mkE "Fbuf" "GetMsg" .read .ring "current framed message span" ``Amcc.Gen.Fbuf.getMsg_spec none
      "dmmeta.fbuf (input)" "never" .linear false
  , mkE "Fbuf" "Msg" .read .ring "cached message span" ``Amcc.Gen.Fbuf.msg_spec none
      "dmmeta.fbuf (input)" "never" .const false

  -- Xref & Cascdel (relational composition)
  , mkE "Xref" "XrefMaybe" .insert .set "all-or-nothing insert into every xref index whose inscond holds" ``Amcc.Gen.Xref.xrefMaybe_spec none
      "dmmeta.xref on row's indexes" "on index growth refusal" .height false
  , mkE "Xref" "Unxref" .remove .set "remove row from every xref index and clear via pointers" ``Amcc.Gen.Xref.unxref_spec none
      "dmmeta.xref on row's indexes" "never" .height false
  , mkE "Cascdel" "Llist" .remove .sequence "delete all rows in Llist" ``Amcc.Gen.Cascdel.llist_after none
      "dmmeta.cascdel on Llist" "never" .linear false
  , mkE "Cascdel" "Rbtree" .remove .sortedByKey "delete all rows in Rbtree" ``Amcc.Gen.Cascdel.rbtree_after none
      "dmmeta.cascdel on Rbtree" "never" .linear false
  , mkE "Cascdel" "Thash" .remove .uniqueByKey "delete all rows in Thash" ``Amcc.Gen.Cascdel.thash_after none
      "dmmeta.cascdel on Thash" "never" .linear false
  , mkE "Cascdel" "Bheap" .remove .multisetByPriority "delete all rows in Bheap" ``Amcc.Gen.Cascdel.bheap_after none
      "dmmeta.cascdel on Bheap" "never" .linear false
  , mkE "Cascdel" "Ptrary" .remove .sequence "delete all rows in Ptrary" ``Amcc.Gen.Cascdel.ptrary_after none
      "dmmeta.cascdel on Ptrary" "never" .linear false
  , mkE "Cascdel" "Ptr" .remove .value "delete pointed row if non-NULL" ``Amcc.Gen.Cascdel.ptr_after none
      "dmmeta.cascdel on Ptr" "never" .const false

  -- BitLib & SpanLib (verified loop-free / byte-span libraries)
  , mkE "BitLib" "amcc_ctz64" .read .bits "ctzN x (0..64)" ``Amcc.Gen.BitLib.ctz64_spec none
      "none (auto-emitted on use)" "never" .const false
  , mkE "BitLib" "amcc_fls64" .read .bits "Bitset.supN x 64 (0..64)" ``Amcc.Gen.BitLib.fls64_spec none
      "none (auto-emitted on use)" "never" .const false
  , mkE "BitLib" "amcc_pow2_64" .read .bits "2 ^ k (k < 64)" ``Amcc.Gen.BitLib.pow2_spec none
      "none (auto-emitted on use)" "never" .const false
  , mkE "BitLib" "amcc_mask_hi64" .read .bits "2^64 - 2^(64 - n) (n ≤ 64)" ``Amcc.Gen.BitLib.maskHi_spec none
      "none (auto-emitted on use)" "never" .const false
  , mkE "SpanLib" "span_eq" .read .sequence "decide (wa = wb)" ``Amcc.View.SpanLib.eq_spec none
      "none (auto-emitted on use)" "never" .linear false
  , mkE "SpanLib" "span_find_byte" .scan .sequence "first index of byte c in w" ``Amcc.View.SpanLib.findByte_spec none
      "none (auto-emitted on use)" "never" .linear false
  , mkE "SpanLib" "span_parse_u64" .read .value "parseU64 w" ``Amcc.View.SpanLib.parseU64_spec none
      "none (auto-emitted on use)" "never" .linear false
  , mkE "SpanLib" "span_parse_i64" .read .value "parseI64 w" ``Amcc.View.SpanLib.parseI64_spec none
      "none (auto-emitted on use)" "never" .linear false

  -- Extension: amcc.lru (LRU recency & age discipline over Llist)
  , mkE "Lru" "Touch" .update .sequence "qs.erase q ++ [q] (optionally stamp agefld := now)" ``Amcc.Gen.Lru.touch_spec none
      "amcc.lru on Llist" "never" .const true
  , mkE "Lru" "MakeRoom" .remove .sequence "evict oldest via Delete until |qs| ≤ max" ``Amcc.Gen.Lru.makeRoom_after none
      "amcc.lru with maxfld; Tpool Delete" "never" .linear true
  , mkE "Lru" "Expire" .remove .sequence "evict oldest via Delete while age < cutoff" ``Amcc.Gen.Lru.expire_after none
      "amcc.lru with agefld; Tpool Delete" "never" .linear true

  -- Extension: amcc.winmm (O(1) sliding-window min/max queue over two Llists)
  , mkE "Winmm" "Best" .read .windowMinMax "(mono isMax val qs).head?" ``Amcc.Gen.Winmm.best_spec (some ``Amcc.View.winmm_best)
      "amcc.winmm on two Llists of one owner" "never" .const false
  , mkE "Winmm" "Push" .insert .windowMinMax "qs ++ [q] (maintain monotone deque)" ``Amcc.Gen.Winmm.push_spec none
      "amcc.winmm on two Llists of one owner" "never" .amortConst false
  , mkE "Winmm" "Pop" .remove .windowMinMax "(qs.head?, qs.tail)" ``Amcc.Gen.Winmm.pop_spec none
      "amcc.winmm on two Llists of one owner" "never" .const false

  -- Extension: amcc.wheel (Stage-A hashed timing wheel over fixed Inlary of Llists)
  , mkE "Wheel" "Add" .insert .timingWheel "if now ≤ due q < now + S then (true, v ++ [q]) else false" ``Amcc.Gen.Wheel.add_ok none
      "amcc.wheel on fixed Inlary of Llist slot structs" "never" .const false
  , mkE "Wheel" "Cancel" .remove .timingWheel "v.erase q" ``Amcc.Gen.Wheel.cancel_spec none
      "amcc.wheel" "never" .const false
  , mkE "Wheel" "PopDue" .remove .timingWheel "pop one timer with due = now, else NULL" ``Amcc.Gen.Wheel.popDue_some none
      "amcc.wheel" "never" .const false
  , mkE "Wheel" "Tick" .update .timingWheel "if no timer at now then (true, now + 1) else false" ``Amcc.Gen.Wheel.tick_ok none
      "amcc.wheel" "never" .const false
  , mkE "Wheel" "NextDue" .read .timingWheel "minDue due v (2^64-1 if empty)" ``Amcc.Gen.Wheel.nextDue_spec (some ``Amcc.View.wheel_nextDue)
      "amcc.wheel" "never" .linear false
  , mkE "Wheel" "PendingN" .read .timingWheel "v.length" ``Amcc.Gen.Wheel.n_spec (some ``Amcc.View.wheel_pendingN)
      "amcc.wheel" "never" .const false

  -- Extension: amcc.rangemap (disjoint [lo, hi) interval map over Rbtree)
  , mkE "Rangemap" "FindCover" .read .rangeMap "zs.find? (lo · ≤ x < hi ·)" ``Amcc.Gen.Rangemap.findCover_spec (some ``Amcc.View.range_findCover)
      "amcc.rangemap on Rbtree sorted by lofld" "never" .height true
  , mkE "Rangemap" "FirstOverlap" .read .rangeMap "zs.find? (lo · < b ∧ a < hi ·)" ``Amcc.Gen.Rangemap.firstOverlap_spec (some ``Amcc.View.range_firstOverlap)
      "amcc.rangemap on Rbtree sorted by lofld" "never" .height true
  , mkE "Rangemap" "InsertMaybe" .insert .rangeMap "if lo < hi and disjoint then (true, insertByLo) else false" ``Amcc.Gen.Rangemap.insertMaybe_ok none
      "amcc.rangemap on Rbtree sorted by lofld" "never" .height true
  , mkE "Rangemap" "InsertMerge" .insert .rangeMap "coalesce overlapping/adjacent intervals via Delete, insert merged" ``Amcc.Gen.Rangemap.insertMerge_after none
      "amcc.rangemap on Rbtree with Tpool Delete" "never" .linear true

  -- Extension: reftype:Ufind (union-find with path halving & union by rank; monotone, not xref)
  , mkE "Ufind" "Insert" .insert .partition "[q] :: v (singleton class)" ``Amcc.Gen.Ufind.insert_spec none
      "reftype:Ufind; record arg; client keeps members alive" "never" .const false
  , mkE "Ufind" "Root" .read .partition "rootOf c m q (read-only)" ``Amcc.Gen.Ufind.root_spec (some ``Amcc.View.ufind_root)
      "reftype:Ufind" "never" .height false
  , mkE "Ufind" "Find" .update .partition "rootOf c m q (path halving; preserves Rep and all roots)" ``Amcc.Gen.Ufind.find_spec none
      "reftype:Ufind" "never" .amortConst false
  , mkE "Ufind" "Union" .update .partition "if diff classes then (true, mergePart v A B) else (false, v)" ``Amcc.Gen.Ufind.union_merged none
      "reftype:Ufind" "never" .amortConst false
  , mkE "Ufind" "SameQ" .update .partition "decide (InSameClass v a b) (with path halving)" ``Amcc.Gen.Ufind.sameQ_spec none
      "reftype:Ufind" "never" .amortConst false
  , mkE "Ufind" "ClassN" .update .partition "C.length for q ∈ C (with path halving)" ``Amcc.Gen.Ufind.classN_spec none
      "reftype:Ufind" "never" .amortConst false
  , mkE "Ufind" "N" .read .partition "(members v).length" ``Amcc.Gen.Ufind.n_spec (some ``Amcc.View.ufind_n)
      "reftype:Ufind" "never" .const false
  , mkE "Ufind" "NClass" .read .partition "v.length" ``Amcc.Gen.Ufind.nclass_spec (some ``Amcc.View.ufind_nclass)
      "reftype:Ufind" "never" .const false
  ]

/-! ## Query helpers for clients -/

/-- Look up an entry by `(construct, op)`. -/
def findEntry? (construct op : String) : Option Entry :=
  manifest.find? (fun e => e.construct == construct && e.op == op)

/-- All operations offered by a given construct. -/
def byConstruct (construct : String) : List Entry :=
  manifest.filter (fun e => e.construct == construct)

/-- All operations across every construct that shares an abstract `ModelKind`. -/
def byModel (m : ModelKind) : List Entry :=
  manifest.filter (fun e => e.model == m)

/-- All distinct constructs in the manifest. -/
def constructs : List String :=
  (manifest.map (·.construct)).eraseDups

/-- All constructs that participate in `dmmeta.xref` (`IxSpec`). -/
def xrefConstructs : List String :=
  ((manifest.filter (·.xref)).map (·.construct)).eraseDups

/-! ## TSV rendering (`docs/CAPABILITIES.tsv`) -/

private def escTsv (s : String) : String :=
  s.replace "\t" " " |>.replace "\n" " "

/-- Render `manifest` as tab-separated values for `docs/CAPABILITIES.tsv`. -/
def renderTsv : String :=
  let banner :=
    "# AMCC capability and theorem manifest (generated by `amcc --manifest` from Amcc.Gen.Manifest).\n" ++
    "# NOTE: `cost` is declared, not proved; `callSpec` and `viewRule` are Lean-checked theorem names.\n" ++
    "construct\top\tkind\tmodel\tmeaning\tcallSpec\tviewRule\trequires\tmayTrap\tcost\txref\n"
  let row (e : Entry) : String :=
    String.intercalate "\t"
      [ escTsv e.construct, escTsv e.op, e.kind.name, e.model.name, escTsv e.meaning
      , e.callSpec.toString, (e.viewRule.map Name.toString).getD ""
      , escTsv e.requires, escTsv e.mayTrap, e.cost.name, if e.xref then "Y" else "N" ] ++ "\n"
  banner ++ String.join (manifest.map row)

/-! ## Completeness, uniqueness, and theorem-existence checks -/

/-- Check that every operation name in `ops` appears in `manifest` under `construct`. -/
def hasAllOps (construct : String) (ops : List String) : Bool :=
  ops.all (fun op => (findEntry? construct op).isSome)

private def noMemB {α : Type} [BEq α] (x : α) : List α → Bool
  | [] => true
  | y :: ys => !(x == y) && noMemB x ys

private def nodupB {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => noMemB x xs && nodupB xs

private theorem not_mem_of_noMemB {α : Type} [BEq α] [LawfulBEq α] {x : α} :
    ∀ {xs : List α}, noMemB x xs = true → x ∉ xs
  | [], _, h => by cases h
  | y :: ys, h, hmem => by
    simp only [noMemB, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases List.mem_cons.mp hmem with rfl | hrest
    · simp at h
    · exact not_mem_of_noMemB h.2 hrest

private theorem nodup_of_nodupB {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs : List α}, nodupB xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupB, Bool.and_eq_true] at h
    exact List.nodup_cons.mpr ⟨not_mem_of_noMemB h.1, nodup_of_nodupB h.2⟩

set_option maxRecDepth 200000 in
/-- No `(construct, op)` pair is listed twice. -/
theorem manifest_unique : (manifest.map (fun e => (e.construct, e.op))).Nodup :=
  nodup_of_nodupB (by decide)

set_option maxRecDepth 200000 in
/-- **`manifest_complete`**: every public operation in `Statements.lean`'s op tables
has a matching entry in `manifest`. Proved by kernel reduction (`decide`). -/
theorem manifest_complete :
    hasAllOps "Llist" (Statements.llistOps.map Prod.fst) = true ∧
    hasAllOps "Rbtree" ((Statements.rbtreeOps.filter (!·.2.2)).map Prod.fst) = true ∧
    hasAllOps "Bheap" ((Statements.bheapOps.filter (!·.2.2)).map Prod.fst) = true ∧
    hasAllOps "Thash" (Statements.thashOps.map Prod.fst) = true ∧
    hasAllOps "Thash(open)" (Statements.ohashOps.map Prod.fst) = true ∧
    hasAllOps "Ptrary" ((Statements.ptraryOps true).map Prod.fst) = true ∧
    hasAllOps "Ptrary" ((Statements.ptraryOps false).map Prod.fst) = true ∧
    hasAllOps "Ptrary(heap)" (Statements.ptraryHOps.map Prod.fst) = true ∧
    hasAllOps "Lary" ((Statements.laryOps "t" none).map Prod.fst) = true ∧
    hasAllOps "Tary" (["AbsReserve", "Reserve", "AbsReserveMaybe", "Alloc", "N", "qFind", "Find", "RemoveAll", "Release"]
      ++ (Statements.taryRestOps "t" true).map Prod.fst
      ++ (Statements.tarySpanOps "t" true).map Prod.fst) = true ∧
    hasAllOps "Inlary(counted)" ((Statements.inlaryVarOps "t" 4 none).map Prod.fst) = true ∧
    hasAllOps "Smallstr" ((Statements.smallstrOps "t" 8).map Prod.fst) = true ∧
    hasAllOps "Varlen" ((Statements.varlenOps "t" 8).map Prod.fst) = true ∧
    hasAllOps "Fbuf" ((Statements.fbufOps "t" .linebuf 8 true).map Prod.fst) = true ∧
    hasAllOps "Bitset" ((Statements.bitsetOps "t" true).map Prod.fst
      ++ (Statements.bitcursOps "t").map Prod.fst) = true ∧
    hasAllOps "Ufind" (Statements.ufindOps.map Prod.fst) = true := by
  decide

/-- Compile-time check (`manifest_specs_exist`): every `callSpec` and every `viewRule`
named in `manifest` MUST exist in the Lean environment specifically as a proved
theorem (`.thmInfo`), never missing, never a `def`, never an `axiom`. -/
elab "#check_manifest_theorems" : command => do
  let env ← getEnv
  let mut missing : List String := []
  for e in manifest do
    match env.find? e.callSpec with
    | some (.thmInfo _) => pure ()
    | _ => missing := missing ++ [s!"{e.construct}.{e.op}: callSpec {e.callSpec} is not a proved theorem"]
    if let some vr := e.viewRule then
      match env.find? vr with
      | some (.thmInfo _) => pure ()
      | _ => missing := missing ++ [s!"{e.construct}.{e.op}: viewRule {vr} is not a proved theorem"]
  if !missing.isEmpty then
    throwError ("manifest_specs_exist failed:\n" ++ String.intercalate "\n" missing)

#check_manifest_theorems

set_option maxRecDepth 200000 in
/-- Witness theorem recording that `#check_manifest_theorems` passed during elaboration. -/
theorem manifest_specs_exist : manifest.all (fun e => e.callSpec != Name.anonymous) = true := by
  decide

/-! ## Spot-check examples (client-style lookups by `rfl`) -/

example : (findEntry? "Rbtree" "FirstGe").map (·.callSpec) = some ``Amcc.Gen.Rbtree.rep_firstGe := rfl
example : (findEntry? "Rbtree" "FirstGe").bind (·.viewRule) = some ``Amcc.View.rbtree_firstGe := rfl
example : (findEntry? "Thash(open)" "Find").map (·.model) = some .uniqueByKey := rfl
example : (findEntry? "Thash" "Find").map (·.model) = some .uniqueByKey := rfl
example : (findEntry? "Lru" "Touch").map (·.callSpec) = some ``Amcc.Gen.Lru.touch_spec := rfl
example : (findEntry? "Winmm" "Best").bind (·.viewRule) = some ``Amcc.View.winmm_best := rfl
example : (findEntry? "Wheel" "NextDue").bind (·.viewRule) = some ``Amcc.View.wheel_nextDue := rfl
example : (findEntry? "Rangemap" "FindCover").bind (·.viewRule) = some ``Amcc.View.range_findCover := rfl
example : (findEntry? "Ufind" "Union").map (·.xref) = some false := rfl
example : (findEntry? "Ufind" "Root").bind (·.viewRule) = some ``Amcc.View.ufind_root := rfl

end Amcc.Gen.Manifest
