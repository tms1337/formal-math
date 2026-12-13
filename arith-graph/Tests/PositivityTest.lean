import ArithGraph.L1_Abstractions.Positivity
/-! Frozen red test for node `Positivity` (owner: reducer). Do not edit in a green lane. -/
open ArithGraph Complex

#print axioms ArithGraph.three_four_one
#print axioms ArithGraph.norm_dirichlet_le
#print axioms ArithGraph.mertens_nonneg

-- contract: the real part of log Z at sigma + i t, for log-coefficients b
example (b : ℕ → ℝ) (σ t : ℝ) :
    reLogZ b σ t = ∑' n : ℕ, b n * (n : ℝ) ^ (-σ) * Real.cos (t * Real.log n) := rfl
-- contract: the trigonometric positivity behind the prime number theorem
example : ∀ θ : ℝ, 0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ) := three_four_one
-- contract: positive weights give unitarity, |Z(sigma + i t)| <= Z(sigma)
example : ∀ (a : ℕ → ℝ), (∀ n, 0 ≤ a n) → ∀ σ t : ℝ,
    Summable (fun n : ℕ => a n * (n : ℝ) ^ (-σ)) →
    ‖∑' n : ℕ, (a n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ ≤
      ∑' n : ℕ, a n * (n : ℝ) ^ (-σ) := norm_dirichlet_le
-- contract: bosonic (log-positive) series satisfy the 3-4-1 inequality
example : ∀ (b : ℕ → ℝ), (∀ n, 0 ≤ b n) → ∀ σ t : ℝ,
    Summable (fun n : ℕ => b n * (n : ℝ) ^ (-σ)) →
    0 ≤ 3 * reLogZ b σ 0 + 4 * reLogZ b σ t + reLogZ b σ (2 * t) := mertens_nonneg

-- NONVAC: a point mass at n = 2 satisfies the summability hypothesis
example : Summable (fun n : ℕ => (if n = 2 then (1 : ℝ) else 0) * (n : ℝ) ^ (-(2 : ℝ))) := by
  apply summable_of_ne_finset_zero (s := {2})
  intro n hn
  simp at hn
  simp [hn]
-- WITNESS: equality at theta = pi, so the inequality is sharp
example : 3 + 4 * Real.cos Real.pi + Real.cos (2 * Real.pi) = 0 := by
  rw [Real.cos_pi, Real.cos_two_pi]; norm_num
-- WITNESS: mertens at the point mass, with t = 1
example : 0 ≤ 3 * reLogZ (fun n => if n = 2 then 1 else 0) 2 0
    + 4 * reLogZ (fun n => if n = 2 then 1 else 0) 2 1
    + reLogZ (fun n => if n = 2 then 1 else 0) 2 (2 * 1) :=
  mertens_nonneg _ (fun n => by split_ifs <;> norm_num) 2 1 (by
    apply summable_of_ne_finset_zero (s := {2})
    intro n hn
    simp at hn
    simp [hn])
