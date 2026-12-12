import Mathlib

/-!
# Height on ℚ

The logarithmic Weil height `ht q = log (max |num q| (den q))`, its nonnegativity,
Northcott finiteness of height balls, and its value on reduced fractions `a / c`.
-/

namespace ArithGraph

/-- The logarithmic height of a rational number. -/
noncomputable def ht (q : ℚ) : ℝ := Real.log ((max q.num.natAbs q.den : ℕ) : ℝ)

theorem ht_nonneg (q : ℚ) : 0 ≤ ht q := by
  unfold ht
  apply Real.log_nonneg
  have h1 : 1 ≤ q.den := q.pos
  have h2 : 1 ≤ max q.num.natAbs q.den := le_max_of_le_right h1
  exact_mod_cast h2

theorem finite_ball (B : ℝ) : {q : ℚ | ht q ≤ B}.Finite := by
  set N : ℕ := ⌊Real.exp B⌋₊ with hN
  have hfin : (((Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (1 : ℕ) N : Finset (ℤ × ℕ)) : Set (ℤ × ℕ))
      ).Finite := Finset.finite_toSet _
  refine (hfin.image (fun p : ℤ × ℕ => (p.1 : ℚ) / (p.2 : ℚ))).subset ?_
  intro q hq
  simp only [Set.mem_ofPred_eq] at hq
  have hpos : (0 : ℝ) < ((max q.num.natAbs q.den : ℕ) : ℝ) := by
    have : 1 ≤ max q.num.natAbs q.den := le_max_of_le_right q.pos
    exact_mod_cast (show 0 < max q.num.natAbs q.den by omega)
  have hle : ((max q.num.natAbs q.den : ℕ) : ℝ) ≤ Real.exp B :=
    (Real.log_le_iff_le_exp hpos).1 hq
  have hmaxN : max q.num.natAbs q.den ≤ N := Nat.le_floor hle
  have hnum : q.num.natAbs ≤ N := le_trans (le_max_left _ _) hmaxN
  have hden : q.den ≤ N := le_trans (le_max_right _ _) hmaxN
  refine ⟨(q.num, q.den), ?_, ?_⟩
  · simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ⟨q.pos, hden⟩⟩ <;> omega
  · simp only
    exact_mod_cast Rat.num_div_den q

theorem ht_div_of_coprime {a c : ℕ} (hc : 0 < c) (hac : a ≤ c) (hcop : a.Coprime c) :
    ht ((a : ℚ) / (c : ℚ)) = Real.log (c : ℝ) := by
  have hc' : (0 : ℤ) < (c : ℤ) := by exact_mod_cast hc
  have hcop' : ((a : ℤ).natAbs).Coprime ((c : ℤ).natAbs) := by
    simpa using hcop
  have hq : ((a : ℚ) / (c : ℚ)) = (((a : ℤ) : ℚ) / ((c : ℤ) : ℚ)) := by push_cast; rfl
  have hnum : ((a : ℚ) / (c : ℚ)).num = (a : ℤ) := by
    rw [hq]; exact Rat.num_div_eq_of_coprime hc' hcop'
  have hden : (((a : ℚ) / (c : ℚ)).den : ℤ) = (c : ℤ) := by
    rw [hq]; exact Rat.den_div_eq_of_coprime hc' hcop'
  have hden' : ((a : ℚ) / (c : ℚ)).den = c := by exact_mod_cast hden
  unfold ht
  rw [hnum, hden', Int.natAbs_natCast, max_eq_right hac]

end ArithGraph
