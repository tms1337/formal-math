import ArithGraph.L6_Top.NineFacts
/-! Frozen red test for node `NineFacts` (OPEN leaf: statement only). -/
open ArithGraph

#print axioms ArithGraph.nineFacts_encoded

-- contract
example : NineFactsEncoded = (StripRH ∧ AbcGraph ∧ RothGraph) := rfl
example : NineFactsEncoded := nineFacts_encoded

-- NONVAC: each conjunct is a meaningful Prop: the graph abc is equivalent to classical abc
example : AbcGraph ↔ AbcClassical := abcGraph_iff_classical
-- WITNESS: the RH conjunct follows from Mathlib's RiemannHypothesis
example (h : RiemannHypothesis) : StripRH := stripRH_of_riemannHypothesis h
