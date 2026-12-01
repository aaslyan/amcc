import Valloc
import Valloc.Refine.Grow
import Valloc.Refine.Init
import Valloc.C.ConstTime
import Valloc.Refine.Destroy

/-! Prints the axioms of every headline result; `scripts/check.sh` checks
that only `propext`, `Classical.choice` and `Quot.sound` appear. -/

#print axioms Valloc.Model.instHeapTlsf
#print axioms Valloc.Model.instPoolPoolM
#print axioms Valloc.Linked.mono
#print axioms Valloc.Refine.alloc_spec
#print axioms Valloc.Refine.free_spec
#print axioms Valloc.Refine.add_region_spec
#print axioms Valloc.Refine.grow_spec
#print axioms Valloc.Refine.fit_spec
#print axioms Valloc.Refine.init_spec
#print axioms Valloc.C.tlsf_alloc_steps
#print axioms Valloc.C.tlsf_free_steps
#print axioms Valloc.C.pool_alloc_steps
#print axioms Valloc.C.pool_free_steps
#print axioms Valloc.Refine.pool_free_spec
#print axioms Valloc.Refine.pool_alloc_spec
#print axioms Valloc.Refine.new_chunk_spec
#print axioms Valloc.Refine.avail_upto_spec
#print axioms Valloc.Refine.reserve_spec
#print axioms Valloc.Refine.pool_destroy_spec
