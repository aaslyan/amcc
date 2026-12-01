import Valloc.Contract
import Valloc.Instances

/-!
# Valloc

A proved TLSF heap and fixed-size pool. Layers, top to bottom:

* `Valloc.Contract`: the laws (what users cite);
* `Valloc.Model`: an executable model of TLSF and the pool, proved to
  satisfy the laws (`Valloc.Instances`);
* `Valloc.C`: a small C semantics and `alloc.h`'s functions in it, proved
  to refine the model.

See `docs/DESIGN.md`.
-/
