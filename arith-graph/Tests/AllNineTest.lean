import ArithGraph.L6_Top.AllNine
/-! Frozen red test for node `AllNine` (OPEN leaf: statement only). -/
open ArithGraph

#print axioms ArithGraph.allNine_encoded

-- contract
example : AllNineEncoded =
    (StripRH ∧ AbcGraph ∧ RothGraph ∧ VojtaP1 ∧ LangGm2 ∧ HilbertPolya ∧ SkolemGraph) := rfl
example : AllNineEncoded := allNine_encoded

-- NONVAC: the first three conjuncts are the earlier encoded facts
example (h : AllNineEncoded) : NineFactsEncoded := ⟨h.1, h.2.1, h.2.2.1⟩
-- WITNESS: the Lang conjunct already gives the proved instance on x + y = 1
example (h : AllNineEncoded) : SpecialOnLine.Finite := specialOnLine_finite_of_lang h.2.2.2.2.1
