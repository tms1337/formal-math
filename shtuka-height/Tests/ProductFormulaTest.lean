/-
FROZEN TEST for node `ProductFormula`.  Written RED, before the module exists.
The green lane owns `ShtukaHeight/Reductions/ProductFormula.lean` ONLY and must
NOT edit this file and must NOT add a `sorry` to dodge it.

Contract this test pins:
  * `ProductFormulaData` is a structure bundling a per-object product-formula
    EQUALITY `pos = neg`, an archimedean lower bound `logc ≤ pos`, and a
    non-archimedean / radical upper bound `neg ≤ (1+ε)·lograd + C`.
  * `logc_le_of_productFormula` chains them to `logc ≤ (1+ε)·lograd + C`.
-/
import ShtukaHeight.Reductions.ProductFormula

open ShtukaHeight.Reductions

-- c2 axiom audit: must list only propext / Classical.choice / Quot.sound.
#print axioms logc_le_of_productFormula

-- NONVAC: the three hypotheses are jointly satisfiable, so the theorem is not
-- vacuously true (a concrete `ProductFormulaData` exists).
example : Nonempty ProductFormulaData :=
  ⟨{ logc := 0, lograd := 0, ε := 1, C := 0, pos := 0, neg := 0,
     hpf := rfl, harch := le_refl 0, hfin := by norm_num }⟩

-- WITNESS: on a concrete instance the chained bound is a true inequality.
example : (0 : ℝ) ≤ (1 + 1) * 0 + 0 := by norm_num

-- WITNESS: the theorem actually produces that bound on the concrete instance.
example :
    logc_le_of_productFormula
      ({ logc := 0, lograd := 0, ε := 1, C := 0, pos := 0, neg := 0,
         hpf := rfl, harch := le_refl 0, hfin := by norm_num } : ProductFormulaData)
      = logc_le_of_productFormula _ := rfl
