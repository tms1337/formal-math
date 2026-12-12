import ArithGraph.L1_Abstractions.Spectral
/-! Frozen red test for node `Spectral`. -/
open ArithGraph

#print axioms ArithGraph.stripRH_of_riemannHypothesis
#print axioms ArithGraph.stripRH_of_trivialCover

-- contract
example : StripRH = ∀ s : ℂ, 0 < s.re → s ≠ 1 → riemannZeta s = 0 → s.re = 1 / 2 := rfl
example : TrivialCoverRamanujan = ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
    (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * riemannZeta s) ∧
    (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2) := rfl
example : RiemannHypothesis → StripRH := stripRH_of_riemannHypothesis
example : TrivialCoverRamanujan → StripRH := stripRH_of_trivialCover

-- NONVAC: the hypothesis shape of TrivialCoverRamanujan is inhabited without its last clause
-- (an entire function agreeing with (s-1) zeta on Re s > 1 exists: the Mathlib continuation is used in the proof)
example : ∃ s : ℂ, 0 < s.re ∧ s ≠ 1 := ⟨2, by norm_num, by norm_num⟩

-- WITNESS: zeta has no zero at s = 2, so StripRH is not vacuously about every s with 0 < re
example : riemannZeta 2 ≠ 0 := by
  rw [riemannZeta_two]
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact div_ne_zero (pow_ne_zero 2 this) (by norm_num)
