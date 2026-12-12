import ArithGraph.L1_Abstractions.Height

/-!
# Mordell-type height bounds for rational points on plane curves

`MordellGraphFor C` says the rational points of `C` have uniformly bounded height,
hence form a finite set. The Fermat quartic satisfies it; the line `x + y = 1` does not.
-/

namespace ArithGraph

/-- The rational points of `C` have uniformly bounded height. -/
def MordellGraphFor (C : ℚ → ℚ → Prop) : Prop :=
  ∃ B : ℝ, ∀ x y : ℚ, C x y → ht x ≤ B ∧ ht y ≤ B

theorem finite_of_mordellGraphFor (C : ℚ → ℚ → Prop) :
    MordellGraphFor C → {p : ℚ × ℚ | C p.1 p.2}.Finite := by
  rintro ⟨B, hB⟩
  refine ((finite_ball B).prod (finite_ball B)).subset ?_
  rintro ⟨x, y⟩ hp
  exact hB x y hp

theorem fermat_quartic_points (x y : ℚ) : x ^ 4 + y ^ 4 = 1 → x = 0 ∨ y = 0 := by
  intro h
  by_contra hxy
  push Not at hxy
  have hF : FermatLastTheoremWith ℚ 4 := fermatLastTheoremFor_iff_rat.1 fermatLastTheoremFour
  exact hF x y 1 hxy.1 hxy.2 one_ne_zero (by rw [h, one_pow])

private theorem pow_four_eq_one {t : ℚ} (h : t ^ 4 = 1) : t = 1 ∨ t = -1 := by
  have h' : (t - 1) * (t + 1) * (t ^ 2 + 1) = 0 := by ring_nf; linarith
  have hpos : t ^ 2 + 1 ≠ 0 := by positivity
  rcases mul_eq_zero.1 h' with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · left; linarith
    · right; linarith
  · exact absurd h1 hpos

private theorem ht_zero : ht 0 = 0 := by simp [ht]
private theorem ht_one : ht 1 = 0 := by simp [ht]
private theorem ht_neg_one : ht (-1) = 0 := by simp [ht]

private theorem ht_of_quartic {t : ℚ} (h : t = 0 ∨ t ^ 4 = 1) : ht t ≤ 0 := by
  rcases h with h | h
  · rw [h, ht_zero]
  · rcases pow_four_eq_one h with h | h
    · rw [h, ht_one]
    · rw [h, ht_neg_one]

theorem mordell_fermat_quartic : MordellGraphFor (fun x y : ℚ => x ^ 4 + y ^ 4 = 1) := by
  refine ⟨0, fun x y h => ?_⟩
  rcases fermat_quartic_points x y h with hx | hy
  · subst hx
    have : y ^ 4 = 1 := by simpa using h
    exact ⟨ht_of_quartic (Or.inl rfl), ht_of_quartic (Or.inr this)⟩
  · subst hy
    have : x ^ 4 = 1 := by simpa using h
    exact ⟨ht_of_quartic (Or.inr this), ht_of_quartic (Or.inl rfl)⟩

theorem mordell_line_false : ¬ MordellGraphFor (fun x y : ℚ => x + y = 1) := by
  intro hM
  have hfin := finite_of_mordellGraphFor _ hM
  have hinf : {p : ℚ × ℚ | p.1 + p.2 = 1}.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n : ℚ), 1 - (n : ℚ))) ?_ ?_
    · intro a b hab
      simpa using congrArg Prod.fst hab
    · intro n
      simp
  exact hinf hfin

end ArithGraph
