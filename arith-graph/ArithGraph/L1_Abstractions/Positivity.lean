import Mathlib

/-!
# Positivity of Dirichlet series

Positive coefficients give the unitarity bound `|Z(σ + i t)| ≤ Z(σ)`, and non-negative
log-coefficients give the Mertens `3-4-1` inequality.
-/

namespace ArithGraph

open Complex

/-- Real part of `log Z(σ + i t)` for log-coefficients `b`. -/
noncomputable def reLogZ (b : ℕ → ℝ) (σ t : ℝ) : ℝ :=
  ∑' n : ℕ, b n * (n : ℝ) ^ (-σ) * Real.cos (t * Real.log n)

/-- `3 + 4 cos θ + cos 2θ = 2 (1 + cos θ)^2 ≥ 0`. -/
theorem three_four_one (θ : ℝ) : 0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ) := by
  rw [Real.cos_two_mul]
  nlinarith [sq_nonneg (1 + Real.cos θ)]

/-- Termwise bound `‖n ^ (-(σ + t i))‖ ≤ n ^ (-σ)`, including `n = 0`. -/
theorem norm_natCast_cpow_le (n : ℕ) (σ t : ℝ) :
    ‖(n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ ≤ (n : ℝ) ^ (-σ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · by_cases hs : -((σ : ℂ) + (t : ℂ) * I) = 0
    · have hσ : σ = 0 := by
        have := congrArg Complex.re hs
        simpa using this
      subst hσ
      rw [hs]
      simp
    · rw [Nat.cast_zero, Complex.zero_cpow hs, norm_zero]
      exact Real.rpow_nonneg (Nat.cast_nonneg 0) _
  · rw [Complex.norm_natCast_cpow_of_pos hn]
    simp

theorem norm_dirichlet_le (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (σ t : ℝ)
    (hs : Summable (fun n : ℕ => a n * (n : ℝ) ^ (-σ))) :
    ‖∑' n : ℕ, (a n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ ≤
      ∑' n : ℕ, a n * (n : ℝ) ^ (-σ) := by
  refine tsum_of_norm_bounded hs.hasSum fun n => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha n)]
  exact mul_le_mul_of_nonneg_left (norm_natCast_cpow_le n σ t) (ha n)

theorem summable_reLogZ_term (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n) (σ t : ℝ)
    (hs : Summable (fun n : ℕ => b n * (n : ℝ) ^ (-σ))) :
    Summable (fun n : ℕ => b n * (n : ℝ) ^ (-σ) * Real.cos (t * Real.log n)) := by
  refine Summable.of_norm_bounded hs fun n => ?_
  have h0 : 0 ≤ b n * (n : ℝ) ^ (-σ) := mul_nonneg (hb n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  rw [norm_mul, Real.norm_of_nonneg h0]
  exact mul_le_of_le_one_right h0 (Real.abs_cos_le_one _)

theorem mertens_nonneg (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n) (σ t : ℝ)
    (hs : Summable (fun n : ℕ => b n * (n : ℝ) ^ (-σ))) :
    0 ≤ 3 * reLogZ b σ 0 + 4 * reLogZ b σ t + reLogZ b σ (2 * t) := by
  have h0 := (summable_reLogZ_term b hb σ 0 hs).mul_left 3
  have h1 := (summable_reLogZ_term b hb σ t hs).mul_left 4
  have h2 := summable_reLogZ_term b hb σ (2 * t) hs
  unfold reLogZ
  rw [← tsum_mul_left, ← tsum_mul_left, ← h0.tsum_add h1, ← (h0.add h1).tsum_add h2]
  refine tsum_nonneg fun n => ?_
  have hθ := three_four_one (t * Real.log n)
  have hn : 0 ≤ b n * (n : ℝ) ^ (-σ) := mul_nonneg (hb n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  simp only [zero_mul, Real.cos_zero, mul_one]
  rw [show 2 * t * Real.log n = 2 * (t * Real.log n) by ring]
  nlinarith [mul_nonneg hn hθ]

end ArithGraph
