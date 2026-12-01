import Valloc.Model.Tlsf
import Valloc.Model.PoolLaws

/-!
# Instances users cite

* `Valloc.Model.Tlsf` is a `Heap`: the TLSF model of `alloc.h`'s heap.
* `Valloc.Model.PoolM H cfg` is a `Pool` over any `Heap H`: the model of
  `alloc.h`'s pool with row size, alignment and rows per chunk from `cfg`.

A user's proofs take `[Heap H]` / `[Pool P H]` and cite the laws in
`Valloc.Contract`; these instances say the laws are met.
-/

namespace Valloc

example : Heap Model.Tlsf := inferInstance
example (cfg : Model.PoolCfg) : Pool (Model.PoolM Model.Tlsf cfg) Model.Tlsf := inferInstance

end Valloc
