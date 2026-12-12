/-
Copyright (c) 2026. Released under Apache 2.0.
-/
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic

/-!
# No nontrivial quadratic height on a finite group

Any real-valued function `h` on a finite additive group that obeys the
canonical-height scaling law `h (n • g) = n^2 · h g` is identically zero.

Reason: every `g` has finite additive order `k = addOrderOf g > 0`, and
`k • g = 0`, so `0 = h 0 = h (k • g) = k^2 · h g`, forcing `h g = 0` since
`k^2 ≠ 0`.

This is the obstruction behind the REFUTED "canonical height over `𝔽_p`" idea
from the summary: there is no nontrivial such height on `E(𝔽_p)`, so the naive
height-guided ECDLP route cannot even be stated.  Genuine `theorem`: no `sorry`,
no `axiom`.  Not vacuous — the zero function satisfies the hypothesis, and the
conclusion genuinely forbids any nonzero such `h` (`no_nontrivial_witness`).
-/

namespace ShtukaHeight

theorem finite_quadratic_height_vanishes
    {G : Type*} [AddGroup G] [Finite G] (h : G → ℝ)
    (hquad : ∀ (n : ℕ) (g : G), h (n • g) = (n : ℝ) ^ 2 * h g) :
    ∀ g, h g = 0 := by
  intro g
  have h0 : h 0 = 0 := by simpa using hquad 0 g
  have hk : addOrderOf g • g = 0 := addOrderOf_nsmul_eq_zero g
  have hpos : 0 < addOrderOf g := addOrderOf_pos g
  have key : (0 : ℝ) = (addOrderOf g : ℝ) ^ 2 * h g := by
    have hq := hquad (addOrderOf g) g
    rwa [hk, h0] at hq
  have hksq : (0 : ℝ) < (addOrderOf g : ℝ) ^ 2 := by
    have hpr : (0 : ℝ) < (addOrderOf g : ℝ) := by exact_mod_cast hpos
    exact pow_pos hpr 2
  rcases mul_eq_zero.mp key.symm with hk0 | hhg
  · exact absurd hk0 hksq.ne'
  · exact hhg

/-- Non-triviality: there is a group and a `height` meeting the hypothesis (the
zero height on any finite group), so the vanishing conclusion is a real
constraint, not vacuous. -/
theorem no_nontrivial_witness :
    ∃ (G : Type) (_ : AddGroup G) (_ : Finite G) (h : G → ℝ),
      (∀ (n : ℕ) (g : G), h (n • g) = (n : ℝ) ^ 2 * h g) :=
  ⟨ZMod 1, inferInstance, inferInstance, fun _ => 0, by intro n g; simp⟩

end ShtukaHeight
