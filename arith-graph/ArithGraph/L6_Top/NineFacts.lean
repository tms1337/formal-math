import ArithGraph.L4_Routes.AbcGraph
import ArithGraph.L1_Abstractions.Proximity
import ArithGraph.L1_Abstractions.Spectral

/-!
# The encoded facts (OPEN)

Three of the nine results, in their graph forms, as one proposition. This is a statement
only: `nineFacts_encoded` is left as `sorry` on purpose and is recorded OPEN in the audit.
It would prove the Riemann hypothesis in the strip, abc and Roth; nothing here does.
-/

namespace ArithGraph

/-- RH in the strip, abc and Roth, in the language of the graph. -/
def NineFactsEncoded : Prop := StripRH ∧ AbcGraph ∧ RothGraph

/-- OPEN: statement only. -/
theorem nineFacts_encoded : NineFactsEncoded := sorry

end ArithGraph
