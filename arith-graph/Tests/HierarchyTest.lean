import ArithGraph.L6_Top.Hierarchy
/-! Frozen red test for node `Hierarchy` (owner: reducer). Do not edit in a green lane. -/
open ArithGraph Complex

#print axioms ArithGraph.hierarchy

-- contract: the statement
example : HierarchyStatement ↔
    ((∀ (a : ℕ → ℝ), (∀ n, 0 ≤ a n) → ∀ σ t : ℝ, Summable (fun n : ℕ => a n * (n : ℝ) ^ (-σ)) →
        ‖∑' n : ℕ, (a n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ ≤
          ∑' n : ℕ, a n * (n : ℝ) ^ (-σ)) ∧
      (∀ (b : ℕ → ℝ), (∀ n, 0 ≤ b n) → ∀ σ t : ℝ, Summable (fun n : ℕ => b n * (n : ℝ) ^ (-σ)) →
        0 ≤ 3 * reLogZ b σ 0 + 4 * reLogZ b σ t + reLogZ b σ (2 * t)) ∧
      ((∀ n, 0 ≤ counterWeight n) ∧
        (∀ {m n : ℕ}, Nat.Coprime m n → counterWeight (m * n) = counterWeight m * counterWeight n) ∧
        (1 : ℂ) + 3 * (2 : ℂ) ^ (-counter_s) = 0 ∧ 1 < counter_s.re) ∧
      ((∀ q : ℝ, 0 ≤ q → IsBosonicLocal (fun k => q ^ k)) ∧
        (∀ c : ℝ, 0 < c → ¬ IsBosonicLocal (fun k => if k = 0 then 1 else if k = 1 then c else 0))) ∧
      ((∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 → walkLen (a * b) = walkLen a + walkLen b) ∧
        (∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 →
          walkLen (Nat.gcd a b) + walkLen (Nat.lcm a b) = walkLen a + walkLen b) ∧
        walkLen (1 + 1) ≠ walkLen 1 + walkLen 1)) := Iff.rfl
example : HierarchyStatement := hierarchy

-- NONVAC: the counterexample point lies to the right of Re s = 1
example : 1 < counter_s.re := hierarchy.2.2.1.2.2.2
-- WITNESS: addition breaks energy conservation
example : walkLen (1 + 1) ≠ walkLen 1 + walkLen 1 := hierarchy.2.2.2.2.2.2
-- WITNESS: the fermionic factor 1 + x is not bosonic
example : ¬ IsBosonicLocal (fun k => if k = 0 then (1 : ℝ) else if k = 1 then 1 else 0) :=
  hierarchy.2.2.2.1.2 1 one_pos
