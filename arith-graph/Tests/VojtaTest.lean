import ArithGraph.L4_Routes.Vojta
/-! Frozen red test for node `Vojta`. -/
open ArithGraph

#print axioms ArithGraph.vojtaP1_iff_abcGraph

-- contract
example : VojtaP1 = ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    ht ((a : ℚ) / (c : ℚ)) ≤ (1 + ε) * support (a * b * c) + C := rfl
example : VojtaP1 ↔ AbcGraph := vojtaP1_iff_abcGraph

-- NONVAC: the archive's tower form gives VojtaP1
example : AbcTowerForm → VojtaP1 := fun h => vojtaP1_iff_abcGraph.mpr (abcGraph_of_towerForm h)
-- WITNESS: at 1 + 8 = 9 the height of the node 1/9 is log 9
example : ht (((1 : ℕ) : ℚ) / ((9 : ℕ) : ℚ)) = Real.log ((9 : ℕ) : ℝ) :=
  ht_div_of_coprime (by norm_num) (by norm_num) (by norm_num)
