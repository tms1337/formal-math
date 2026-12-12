import ArithGraph.L3_Instances.Mordell
import ArithGraph.L4_Routes.Vojta
import ArithGraph.L3_Instances.ZilberPink
import ArithGraph.L1_Abstractions.Shtuka
import ArithGraph.L3_Instances.Skolem
import ArithGraph.L6_Top.NineFacts

/-!
# Every encoded statement (OPEN)

The graph forms of the results, as one proposition: RH in the strip, abc, Roth, Vojta on `P¹`,
Lang's torsion finiteness for lines in `𝔾ₘ²`, a Hilbert–Pólya operator (the role of an absolute
shtuka), and the Skolem–Mahler–Lech shape for walk counts. `allNine_encoded` is `sorry` on
purpose and is recorded OPEN. Mordell appears only through its proved quartic instance, since
the genus of a general curve is not defined here.
-/

namespace ArithGraph

/-- Every encoded statement of the dictionary. -/
def AllNineEncoded : Prop :=
  StripRH ∧ AbcGraph ∧ RothGraph ∧ VojtaP1 ∧ LangGm2 ∧ HilbertPolya ∧ SkolemGraph

/-- OPEN: statement only. -/
theorem allNine_encoded : AllNineEncoded := sorry

end ArithGraph
