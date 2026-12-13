import ArithGraph.L3_Instances.LeeYangCounter
/-! Frozen red test for node `LeeYangCounter` (owner: reducer). Do not edit in a green lane. -/
open ArithGraph Complex

#print axioms ArithGraph.counter_factor_zero
#print axioms ArithGraph.one_lt_counter_s_re
#print axioms ArithGraph.counterWeight_nonneg
#print axioms ArithGraph.counterWeight_mul

-- contract: the point s = log2 3 + i pi / log 2
example : counter_s = ((Real.log 3 / Real.log 2 : ℝ) : ℂ) + ((Real.pi / Real.log 2 : ℝ) : ℂ) * I := rfl
-- contract: the weight 1 on odd n, 3 on n = 2 * odd, 0 otherwise
example (n : ℕ) : counterWeight n = if n % 2 = 1 then 1 else if n % 4 = 2 then 3 else 0 := rfl
-- contract: its Euler factor at 2 vanishes at counter_s
example : (1 : ℂ) + 3 * (2 : ℂ) ^ (-counter_s) = 0 := counter_factor_zero
-- contract: inside the half-plane of absolute convergence (Re s > 1)
example : 1 < counter_s.re := one_lt_counter_s_re
-- contract: positive (P) and multiplicative (X)
example : ∀ n, 0 ≤ counterWeight n := counterWeight_nonneg
example : ∀ {m n : ℕ}, Nat.Coprime m n → counterWeight (m * n) = counterWeight m * counterWeight n :=
  @counterWeight_mul

-- NONVAC: a coprime pair
example : counterWeight (3 * 2) = counterWeight 3 * counterWeight 2 := counterWeight_mul (by norm_num)
-- WITNESS: the local weights at 2 and an odd value
example : counterWeight 2 = 3 ∧ counterWeight 4 = 0 ∧ counterWeight 15 = 1 := by
  norm_num [counterWeight]
-- WITNESS: 6 = 2 * 3 carries weight 3
example : counterWeight 6 = 3 := by norm_num [counterWeight]
