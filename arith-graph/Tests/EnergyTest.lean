import ArithGraph.L0_Prelude.Energy
/-! Frozen red test for node `Energy` (owner: reducer). Do not edit in a green lane. -/
open ArithGraph

#print axioms ArithGraph.walkLen_mul
#print axioms ArithGraph.walkLen_gcd_add_lcm
#print axioms ArithGraph.walkLen_eq_support_add_excess
#print axioms ArithGraph.walkLen_add_ne

-- contract: multiplication conserves energy
example : ∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 → walkLen (a * b) = walkLen a + walkLen b := @walkLen_mul
-- contract: gcd and lcm together conserve energy
example : ∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 →
    walkLen (Nat.gcd a b) + walkLen (Nat.lcm a b) = walkLen a + walkLen b := @walkLen_gcd_add_lcm
-- contract: energy splits into support (radical) plus excess
example : ∀ {n : ℕ}, n ≠ 0 → walkLen n = support n + walkLen (n / rad n) :=
  @walkLen_eq_support_add_excess
-- contract: addition does not conserve energy
example : walkLen (1 + 1) ≠ walkLen 1 + walkLen 1 := walkLen_add_ne

-- NONVAC: the hypotheses are satisfiable
example : walkLen (12 * 35) = walkLen 12 + walkLen 35 := walkLen_mul (by norm_num) (by norm_num)
-- NONVAC
example : walkLen 12 = support 12 + walkLen (12 / rad 12) :=
  walkLen_eq_support_add_excess (by norm_num)
-- WITNESS: gcd 12 18 = 6 and lcm 12 18 = 36
example : walkLen 6 + walkLen 36 = walkLen 12 + walkLen 18 := by
  rw [show (6 : ℕ) = Nat.gcd 12 18 by norm_num, show (36 : ℕ) = Nat.lcm 12 18 by norm_num]
  exact walkLen_gcd_add_lcm (by norm_num) (by norm_num)
-- WITNESS: 1 + 1 = 2 creates energy log 2 from nothing
example : walkLen 1 + walkLen 1 = 0 ∧ walkLen (1 + 1) = Real.log 2 := by
  refine ⟨?_, ?_⟩
  · rw [walkLen_eq_log one_ne_zero]; simp
  · rw [walkLen_eq_log (by norm_num)]; norm_num
