import ArithGraph.L1_Abstractions.Height
/-! Frozen red test for node `Height`. -/
open ArithGraph

#print axioms ArithGraph.ht_nonneg
#print axioms ArithGraph.finite_ball
#print axioms ArithGraph.ht_div_of_coprime

-- contract
example (q : ℚ) : ht q = Real.log ((max q.num.natAbs q.den : ℕ) : ℝ) := rfl
example : ∀ q : ℚ, 0 ≤ ht q := ht_nonneg
example : ∀ B : ℝ, {q : ℚ | ht q ≤ B}.Finite := finite_ball
example : ∀ {a c : ℕ}, 0 < c → a ≤ c → a.Coprime c → ht ((a : ℚ) / (c : ℚ)) = Real.log (c : ℝ) :=
  @ht_div_of_coprime

-- NONVAC: the coprimality hypothesis is met at a = 1, c = 9
example : ht (((1 : ℕ) : ℚ) / ((9 : ℕ) : ℚ)) = Real.log ((9 : ℕ) : ℝ) :=
  ht_div_of_coprime (by norm_num) (by norm_num) (by norm_num)

-- WITNESS: the node 0 sits at the root
example : ht 0 = 0 := by simp [ht]
-- WITNESS: the ball of radius log 2 is finite
example : {q : ℚ | ht q ≤ Real.log 2}.Finite := finite_ball _
