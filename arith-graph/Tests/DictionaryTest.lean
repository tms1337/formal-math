import ArithGraph.L6_Top.Dictionary
/-! Frozen red test for node `Dictionary` (top). -/
open ArithGraph

#print axioms ArithGraph.dictionary

-- contract: every proved bridge, in one statement
example : (∀ {n : ℕ}, n ≠ 0 → walkLen n = Real.log n) ∧
    (∀ n : ℕ, support n ≤ walkLen n) ∧
    (AbcGraph ↔ AbcClassical) ∧
    (AbcTowerForm → AbcGraph) ∧
    (∀ {α x y r : ℝ}, 1 < y → α ≠ x → (prox α x < r * Real.log y ↔ y ^ (-r) < |α - x|)) ∧
    (RiemannHypothesis → StripRH) ∧
    (TrivialCoverRamanujan → StripRH) ∧
    (∀ n : ℕ, (fibM ^ n) 0 1 = (Nat.fib n : ℤ)) := dictionary

-- NONVAC: a component used on a concrete input
example : walkLen 6 = Real.log 6 := dictionary.1 (by norm_num)
-- WITNESS: the Fibonacci walk component at n = 7
example : (fibM ^ 7) 0 1 = 13 := by rw [dictionary.2.2.2.2.2.2.2]; rfl
