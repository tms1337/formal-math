import ArithGraph.L4_Routes.AbcGraph
/-! Frozen red test for node `AbcGraph`. -/
open ArithGraph

#print axioms ArithGraph.abcGraph_iff_classical
#print axioms ArithGraph.abcGraph_of_towerForm
#print axioms ArithGraph.abc_epsilon_zero_false

-- contract: definitions
example : AbcGraph = ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    walkLen c ≤ (1 + ε) * support (a * b * c) + C := rfl
example : AbcClassical = ∀ ε > (0 : ℝ), ∃ K > (0 : ℝ), ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ (1 + ε) := rfl
example (h x : ℕ) : tower (h + 1) x = 2 ^ tower h x := rfl
example (x : ℕ) : tower 0 x = x := rfl
example : AbcTowerForm = ∀ n : ℕ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    (c : ℝ) ≤ (tower 3 (12 * n + 90) : ℝ) * (rad (a * b * c) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) := rfl

-- contract: statements
example : AbcGraph ↔ AbcClassical := abcGraph_iff_classical
example : AbcTowerForm → AbcGraph := abcGraph_of_towerForm
example : ¬ ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    walkLen c ≤ (1 + 0) * support (a * b * c) + 0 := abc_epsilon_zero_false

-- NONVAC: the triple hypotheses are satisfiable (1 + 8 = 9)
example : 0 < 1 ∧ 0 < 8 ∧ Nat.Coprime 1 8 ∧ 1 + 8 = 9 := by decide

-- WITNESS: the graph form at eps = 0 needs C > 0 (1 + 8 = 9 is an abc hit)
example : ¬ ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    walkLen c ≤ (1 + 0) * support (a * b * c) + 0 := abc_epsilon_zero_false
-- FALSIFIER: an instance of the classical form with K = 2, eps = 1 at 1 + 8 = 9: 9 <= 2 * 6^2
example : (9 : ℝ) ≤ 2 * (6 : ℝ) ^ ((1 : ℝ) + 1) := by norm_num
