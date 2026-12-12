/-
Copyright (c) 2026. Released under Apache 2.0.

Product-formula skeleton of the Vojta-shaped height argument.

A `ProductFormulaData` bundles, for one object, the pieces a height proof
produces: an archimedean "size" `pos`, a non-archimedean "defect" `neg`, the
adelic PRODUCT FORMULA as the EQUALITY `pos = neg`, an archimedean lower bound
`logc ≤ pos` on the size, and a non-archimedean/radical upper bound
`neg ≤ (1+ε)·lograd + C`.

`logc_le_of_productFormula` chains them to `logc ≤ (1+ε)·lograd + C`.

HONESTY: this theorem is unconditional and non-vacuous. It does NOT prove abc.
The abc-strength content is isolated in the FIELD `hfin`, the non-archimedean
bound, which a caller must supply; the product formula only transfers the
archimedean lower bound to the non-archimedean side.
-/
import Mathlib

namespace ShtukaHeight.Reductions

/-- Pieces of a Vojta-shaped height estimate for one object:
`pos` = archimedean size, `neg` = non-archimedean defect,
`hpf` = product formula (they are equal), `harch` = size lower bound,
`hfin` = non-archimedean/radical upper bound (the abc-strength input). -/
structure ProductFormulaData where
  logc : ℝ
  lograd : ℝ
  ε : ℝ
  C : ℝ
  pos : ℝ
  neg : ℝ
  hpf : pos = neg
  harch : logc ≤ pos
  hfin : neg ≤ (1 + ε) * lograd + C

/-- Chaining the archimedean lower bound, the product-formula equality, and the
non-archimedean upper bound gives the height inequality `logc ≤ (1+ε)·lograd + C`. -/
theorem logc_le_of_productFormula (D : ProductFormulaData) :
    D.logc ≤ (1 + D.ε) * D.lograd + D.C := by
  have h := D.harch
  rw [D.hpf] at h
  exact le_trans h D.hfin

end ShtukaHeight.Reductions
