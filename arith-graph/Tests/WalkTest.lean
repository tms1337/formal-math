import ArithGraph.L0_Prelude.Walk
/-! Frozen red test for node `Walk` (owner: reducer). Do not edit in a green lane. -/
open ArithGraph

#print axioms ArithGraph.walkLen_eq_log
#print axioms ArithGraph.support_eq_log_rad
#print axioms ArithGraph.support_le_walkLen
#print axioms ArithGraph.one_le_rad

-- contract: the definitions, by `rfl`
example (n : ℕ) : walkLen n = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p := rfl
example (n : ℕ) : support n = ∑ p ∈ n.primeFactors, Real.log p := rfl
example (n : ℕ) : rad n = ∏ p ∈ n.primeFactors, p := rfl

-- contract: the statements
example : ∀ {n : ℕ}, n ≠ 0 → walkLen n = Real.log n := @walkLen_eq_log
example : ∀ n : ℕ, support n = Real.log (rad n) := support_eq_log_rad
example : ∀ n : ℕ, support n ≤ walkLen n := support_le_walkLen
example : ∀ n : ℕ, 1 ≤ rad n := one_le_rad

-- NONVAC: the hypothesis of walkLen_eq_log is satisfiable, and the closed walk of 12 has length log 12
example : walkLen 12 = Real.log 12 := walkLen_eq_log (by norm_num)

-- WITNESS: rad 8 = 2 and rad 9 = 3, so support (1*8*9) = log 6 < log 9 = walkLen 9 (the abc hit 1+8=9)
example : rad 8 = 2 := by
  rw [rad, show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two]
  simp
-- WITNESS
example : support (1 * 8 * 9) < walkLen 9 := by
  rw [support_eq_log_rad, walkLen_eq_log (by norm_num)]
  have h : rad (1 * 8 * 9) = 6 := by
    rw [rad, show (1 * 8 * 9 : ℕ) = 2 ^ 3 * 3 ^ 2 by norm_num,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three]
    decide
  rw [h]
  exact Real.log_lt_log (by norm_num) (by norm_num)
