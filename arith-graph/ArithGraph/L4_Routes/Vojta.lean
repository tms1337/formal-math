import ArithGraph.L1_Abstractions.Height
import ArithGraph.L4_Routes.AbcGraph

/-!
# Vojta on `P^1 \ {0, 1, ∞}`

For coprime `a + b = c`, the height of the point `a / c` is `log c`, which is the walk length of
`c`. So Vojta's inequality for `P^1` minus three points, with the truncated counting function
`support (a * b * c)`, is exactly the graph form of abc.
-/

namespace ArithGraph

/-- Vojta's inequality on `P^1 \ {0, 1, ∞}` for the points `a / c` with coprime `a + b = c`. -/
def VojtaP1 : Prop := ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b →
    a + b = c → ht ((a : ℚ) / (c : ℚ)) ≤ (1 + ε) * support (a * b * c) + C

/-- For coprime `a + b = c`, the height of `a / c` is the walk length of `c`. -/
theorem ht_div_eq_walkLen {a b c : ℕ} (ha : 0 < a) (hab : a.Coprime b) (habc : a + b = c) :
    ht ((a : ℚ) / (c : ℚ)) = walkLen c := by
  have hcop : a.Coprime c := by
    rw [← habc]
    exact Nat.coprime_self_add_right.mpr hab
  rw [ht_div_of_coprime (by omega) (by omega) hcop, walkLen_eq_log (by omega)]

theorem vojtaP1_iff_abcGraph : VojtaP1 ↔ AbcGraph := by
  constructor
  · intro h ε hε
    obtain ⟨C, hC⟩ := h ε hε
    refine ⟨C, fun a b c ha hb hab habc => ?_⟩
    rw [← ht_div_eq_walkLen ha hab habc]
    exact hC a b c ha hb hab habc
  · intro h ε hε
    obtain ⟨C, hC⟩ := h ε hε
    refine ⟨C, fun a b c ha hb hab habc => ?_⟩
    rw [ht_div_eq_walkLen ha hab habc]
    exact hC a b c ha hb hab habc

end ArithGraph
