import ArithGraph.L1_Abstractions.Proximity
/-! Frozen red test for node `Proximity`. -/
open ArithGraph

#print axioms ArithGraph.prox_lt_iff
#print axioms ArithGraph.prox_nonneg_of_le_one

-- contract
example (α x : ℝ) : prox α x = -Real.log |α - x| := rfl
example : ∀ {α x y r : ℝ}, 1 < y → α ≠ x → (prox α x < r * Real.log y ↔ y ^ (-r) < |α - x|) := @prox_lt_iff
example : ∀ {α x : ℝ}, α ≠ x → |α - x| ≤ 1 → 0 ≤ prox α x := @prox_nonneg_of_le_one
example : RothGraph = ∀ α : ℝ, IsAlgebraic ℚ α → Irrational α → ∀ ε > 0, ∃ H : ℝ, ∀ x y : ℤ, 0 < y →
    H ≤ Real.log y → prox α ((x : ℝ) / y) < (2 + ε) * Real.log y := rfl

-- NONVAC: the hypotheses of RothGraph are met by sqrt 2
example : IsAlgebraic ℚ (Real.sqrt 2) ∧ Irrational (Real.sqrt 2) := by
  refine ⟨?_, irrational_sqrt_two⟩
  refine ⟨Polynomial.X ^ 2 - Polynomial.C 2, ?_, ?_⟩
  · intro h
    have := congrArg (Polynomial.eval 0) h
    simp at this
  · simp

-- WITNESS: 1 is a rational node within distance sqrt 2 - 1 < 1 of sqrt 2, so its proximity is >= 0
example : 0 ≤ prox (Real.sqrt 2) 1 := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : Real.sqrt 2 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine prox_nonneg_of_le_one (ne_of_gt h1) ?_
  rw [abs_of_pos (by linarith)]
  linarith
