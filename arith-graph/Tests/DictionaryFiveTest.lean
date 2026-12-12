import ArithGraph.L6_Top.DictionaryFive
/-! Frozen red test for node `DictionaryFive` (top, wave 5). -/
open ArithGraph

#print axioms ArithGraph.dictionary_five

-- contract: every bridge added for the five missing facts
example : (∀ B : ℝ, {q : ℚ | ht q ≤ B}.Finite) ∧
    MordellGraphFor (fun x y : ℚ => x ^ 4 + y ^ 4 = 1) ∧
    ¬ MordellGraphFor (fun x y : ℚ => x + y = 1) ∧
    (VojtaP1 ↔ AbcGraph) ∧
    SpecialOnLine.Finite ∧
    (HilbertPolya → StripRH) ∧
    (∀ c u0 : ℤ, (∃ k, geomSeq c u0 k = 0) ↔ (u0 = 0 ∨ c = 0)) := dictionary_five

-- NONVAC: the Mordell component used on its curve
example : {p : ℚ × ℚ | p.1 ^ 4 + p.2 ^ 4 = 1}.Finite :=
  finite_of_mordellGraphFor _ dictionary_five.2.1
-- WITNESS: Vojta on P^1 and abc stand or fall together
example : AbcTowerForm → VojtaP1 := fun h => dictionary_five.2.2.2.1.mpr (abcGraph_of_towerForm h)
