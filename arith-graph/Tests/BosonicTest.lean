import ArithGraph.L1_Abstractions.Bosonic
/-! Frozen red test for node `Bosonic` (owner: reducer). Do not edit in a green lane. -/
open ArithGraph

#print axioms ArithGraph.geometric_bosonic
#print axioms ArithGraph.fermion_not_bosonic
#print axioms ArithGraph.gcd_local

-- contract: a local factor sum a_k x^k (a_0 = 1) is bosonic when x F'/F = sum c_k x^k has c >= 0,
-- i.e. log F has non-negative coefficients (c_k = k * b_k)
example (a : ℕ → ℝ) : IsBosonicLocal a ↔ (a 0 = 1 ∧ ∃ c : ℕ → ℝ, (∀ k, 0 ≤ c k) ∧
    ∀ k : ℕ, 1 ≤ k → (k : ℝ) * a k = ∑ j ∈ Finset.Icc 1 k, c j * a (k - j)) := Iff.rfl
-- contract: geometric (bose) local factors are bosonic
example : ∀ q : ℝ, 0 ≤ q → IsBosonicLocal (fun k => q ^ k) := geometric_bosonic
-- contract: the fermionic factor 1 + c x (occupation 0 or 1) is not
example : ∀ c : ℝ, 0 < c →
    ¬ IsBosonicLocal (fun k => if k = 0 then 1 else if k = 1 then c else 0) := fermion_not_bosonic
-- contract: gcd of two geometric samples is geometric with ratio q^2
example : ∀ q : ℝ, (fun k : ℕ => q ^ k * q ^ k) = fun k => (q ^ 2) ^ k := gcd_local

-- NONVAC: the zeta factor at p = 2, s = 1
example : IsBosonicLocal (fun k => (1 / 2 : ℝ) ^ k) := geometric_bosonic _ (by norm_num)
-- WITNESS: the radical's local factor 1 + x is not bosonic
example : ¬ IsBosonicLocal (fun k => if k = 0 then (1 : ℝ) else if k = 1 then 1 else 0) :=
  fermion_not_bosonic 1 one_pos
-- WITNESS: gcd of two samples at q = 1/2 is bosonic (ratio 1/4)
example : IsBosonicLocal (fun k => (1 / 2 : ℝ) ^ k * (1 / 2) ^ k) := by
  rw [gcd_local]; exact geometric_bosonic _ (by positivity)
