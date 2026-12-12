/-
Axiom audit.  Building this file prints the axioms each headline theorem
depends on.  A genuine, gap-free proof shows exactly:
  [propext, Classical.choice, Quot.sound]
Anything more (e.g. `sorryAx`) means the result is NOT closed.
-/
import ShtukaHeight.Core.ConditionalBound
import ShtukaHeight.Negative.NoFiniteFieldHeight

#print axioms ShtukaHeight.height_guided_bound
#print axioms ShtukaHeight.height_guided_bound_sat
#print axioms ShtukaHeight.finite_quadratic_height_vanishes
#print axioms ShtukaHeight.no_nontrivial_witness
