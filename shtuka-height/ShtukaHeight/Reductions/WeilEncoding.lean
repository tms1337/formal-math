/-
Copyright (c) 2026. Released under Apache 2.0.
-/
import ShtukaHeight.Reductions.AbcFromH
import ShtukaHeight.Reductions.HeightPipeline
import ShtukaHeight.Conjecture.Radical

/-!
# A genuine geometric encoding: the projective line minus three points

`trivialEncoding` showed the `AbcEncoding` interface alone carries no content:
there `(H)` is simply false.  Here is an encoding with real geometric meaning.

* Carrier: rational points `x = u / v` of the projective line (lowest terms, `v > 0`).
* Height: the Weil height `h(x) = log max(|u|, v)`.
* Radical floor: the truncated counting function of the divisor `0 + 1 + ∞`,
  `ρ(x) = log rad(|u| · v · |v − u|)` — each prime where `x` meets `0`, `∞` or `1`
  modulo `p`, counted once.
* Encoding: the triple `(a, b, c)` goes to `x = a / c`, so `h = log c` and
  `ρ = log rad(abc)`.

Main result (`weil_heightHypothesis_iff_abc`): on this encoding the height
hypothesis `(H)` is **equivalent** to abc.  In other words, the truncated Vojta
inequality for the projective line minus `{0, 1, ∞}` over `ℚ` is abc — the
standard dictionary, now machine-checked with elementary definitions.

* `⟸` uses abc on a positive triple built from `x`; there are three sign cases
  (`0 < u < v`, `0 < v < u`, `u < 0`) plus the two degenerate points `0` and `1`.
* `⟹` is the existing N1 (`abc_of_heightHypothesis`).

So `(H)` on a faithful encoding is exactly as strong as abc — no stronger, no
weaker.  All theorems are gap-free (standard three axioms).
-/

namespace ShtukaHeight.Reductions

open ShtukaHeight.Conjecture

/-- The Weil height on `ℚ ⊂ ℙ¹(ℚ)`: `log max(|num|, den)`. -/
noncomputable def weilHeight (x : ℚ) : ℝ :=
  Real.log ((max x.num.natAbs x.den : ℕ) : ℝ)

/-- Truncated counting function of `0 + 1 + ∞`: `log rad(|u| · v · |v − u|)`. -/
noncomputable def countingFloor (x : ℚ) : ℝ :=
  Real.log ((rad (x.num.natAbs * x.den * ((x.den : ℤ) - x.num).natAbs) : ℕ) : ℝ)

/-- For coprime `a, c` with `c > 0`, the fraction `a / c` is already in lowest terms. -/
theorem num_den_div {a c : ℕ} (hc : 0 < c) (hac : Nat.Coprime a c) :
    ((a : ℚ) / c).num = a ∧ ((a : ℚ) / c).den = c := by
  have e : ((a : ℚ) / c) = ((a : ℤ) : ℚ) / ((c : ℤ) : ℚ) := by push_cast; rfl
  have hc' : (0 : ℤ) < c := by exact_mod_cast hc
  have hcop : Nat.Coprime (a : ℤ).natAbs (c : ℤ).natAbs := by simpa using hac
  refine ⟨?_, ?_⟩
  · rw [e]; exact Rat.num_div_eq_of_coprime hc' hcop
  · rw [e]; exact_mod_cast Rat.den_div_eq_of_coprime hc' hcop

/-- **The Weil encoding of abc triples.** -/
noncomputable def weilEncoding : AbcEncoding where
  S := ℚ
  h := weilHeight
  ρ := countingFloor
  enc := fun a _ c => (a : ℚ) / c
  height_eq := by
    intro a b c ha hb hsum hab
    have hac : Nat.Coprime a c := by
      subst hsum; exact Nat.coprime_self_add_right.mpr hab
    obtain ⟨hn, hd⟩ := num_den_div (by omega) hac
    simp only [weilHeight, hn, hd, Int.natAbs_natCast]
    rw [max_eq_right (by omega)]
  floor_eq := by
    intro a b c ha hb hsum hab
    have hac : Nat.Coprime a c := by
      subst hsum; exact Nat.coprime_self_add_right.mpr hab
    obtain ⟨hn, hd⟩ := num_den_div (by omega) hac
    simp only [countingFloor, hn, hd, Int.natAbs_natCast]
    have hb' : ((c : ℤ) - (a : ℤ)).natAbs = b := by omega
    rw [hb', show a * c * b = a * b * c by ring]

/-- Every rational point is either degenerate (`0` or `1`, height `0`) or comes from
a positive coprime triple `p + q` with the same counting product and larger `c`. -/
theorem point_cases (x : ℚ) :
    max x.num.natAbs x.den = 1 ∨
      ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ Nat.Coprime p q ∧ max x.num.natAbs x.den ≤ p + q ∧
        x.num.natAbs * x.den * ((x.den : ℤ) - x.num).natAbs = p * q * (p + q) := by
  have hcop : x.num.natAbs.Coprime x.den := x.reduced
  have hv : 0 < x.den := x.den_pos
  rcases lt_trichotomy x.num 0 with hu | hu | hu
  · -- `u < 0`: triple `|u| + v`
    right
    refine ⟨x.num.natAbs, x.den, by omega, hv, hcop, by omega, ?_⟩
    have : ((x.den : ℤ) - x.num).natAbs = x.num.natAbs + x.den := by omega
    rw [this]
  · -- `u = 0`: the point `0`, so `v = 1`
    left
    have h0 : x.num.natAbs = 0 := by simp [hu]
    rw [h0, Nat.coprime_zero_left] at hcop
    rw [h0, hcop]; rfl
  · -- `u > 0`
    rcases lt_trichotomy x.num.natAbs x.den with hlt | heq | hgt
    · -- `0 < u < v`: triple `u + (v − u) = v`
      right
      obtain ⟨q, hq⟩ : ∃ q, x.den = x.num.natAbs + q := ⟨x.den - x.num.natAbs, by omega⟩
      rw [hq] at hcop
      refine ⟨x.num.natAbs, q, by omega, by omega, Nat.coprime_self_add_right.mp hcop,
        by omega, ?_⟩
      have : ((x.den : ℤ) - x.num).natAbs = q := by omega
      rw [this, hq]; ring
    · -- `u = v`: the point `1`
      left
      rw [heq, Nat.coprime_self] at hcop
      rw [heq, hcop]; rfl
    · -- `0 < v < u`: triple `v + (u − v) = u`
      right
      obtain ⟨q, hq⟩ : ∃ q, x.num.natAbs = x.den + q := ⟨x.num.natAbs - x.den, by omega⟩
      rw [hq] at hcop
      refine ⟨x.den, q, hv, by omega, Nat.coprime_self_add_right.mp hcop.symm, by omega, ?_⟩
      have : ((x.den : ℤ) - x.num).natAbs = q := by omega
      rw [this, hq]; ring

/-- abc in logarithmic form for one positive coprime triple `p + q`. -/
theorem abc_log_triple {ε C : ℝ} (hC : 0 < C)
    (habc : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ C * (rad (a * b * c) : ℝ) ^ (1 + ε))
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : Nat.Coprime p q) :
    Real.log ((p + q : ℕ) : ℝ) ≤ Real.log C + (1 + ε) * Real.log (rad (p * q * (p + q)) : ℝ) := by
  have hR : (0 : ℝ) < (rad (p * q * (p + q)) : ℝ) := by exact_mod_cast rad_pos _
  have hc0 : (0 : ℝ) < ((p + q : ℕ) : ℝ) := by exact_mod_cast (show 0 < p + q by omega)
  have h := Real.log_le_log hc0 (habc p q (p + q) hp hq rfl hpq)
  rwa [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hR _).ne', Real.log_rpow hR] at h

/-- **Idea 4 (proved).**  On the Weil encoding, the height hypothesis `(H)` is
equivalent to abc: truncated Vojta for `ℙ¹ ∖ {0, 1, ∞}` over `ℚ` is abc. -/
theorem weil_heightHypothesis_iff_abc :
    HeightHypothesis weilEncoding.h weilEncoding.ρ ↔ AbcConjecture := by
  constructor
  · exact abc_of_heightHypothesis weilEncoding
  · intro habc ε hε
    obtain ⟨C, hC⟩ := habc ε hε
    -- the abc constant is positive (test on `1 + 1 = 2`)
    have hCpos : 0 < C := by
      have h2 := hC 1 1 2 one_pos one_pos rfl (Nat.coprime_one_left 1)
      have hR : (0 : ℝ) < (rad (1 * 1 * 2) : ℝ) ^ (1 + ε) :=
        Real.rpow_pos_of_pos (by exact_mod_cast rad_pos _) _
      by_contra hneg
      have : C * (rad (1 * 1 * 2) : ℝ) ^ (1 + ε) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hneg) hR.le
      norm_num at h2; linarith
    refine ⟨max (Real.log C) 0, fun x => ?_⟩
    show weilHeight x ≤ (1 + ε) * countingFloor x + max (Real.log C) 0
    have hρ0 : 0 ≤ countingFloor x := by
      unfold countingFloor
      exact Real.log_nonneg (by exact_mod_cast rad_pos _)
    have hρε : 0 ≤ (1 + ε) * countingFloor x := mul_nonneg (by linarith) hρ0
    rcases point_cases x with h1 | ⟨p, q, hp, hq, hpq, hmax, hprod⟩
    · -- degenerate point: height `0`
      have : weilHeight x = 0 := by
        unfold weilHeight; rw [h1]; simp
      rw [this]
      linarith [le_max_right (Real.log C) 0]
    · have hm0 : (0 : ℝ) < ((max x.num.natAbs x.den : ℕ) : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le x.den_pos (le_max_right _ _))
      have h1 : weilHeight x ≤ Real.log ((p + q : ℕ) : ℝ) :=
        Real.log_le_log hm0 (by exact_mod_cast hmax)
      have h2 := abc_log_triple hCpos hC hp hq hpq
      have h3 : Real.log (rad (p * q * (p + q)) : ℝ) = countingFloor x := by
        unfold countingFloor; rw [hprod]
      rw [h3] at h2
      linarith [le_max_left (Real.log C) 0]

/-- Sanity witness: the encoding of `1 + 8 = 9` is the point `1/9`, of Weil height
`log 9` and counting floor `log 6`. -/
theorem weilEncoding_witness :
    weilEncoding.h (weilEncoding.enc 1 8 9) = Real.log 9 ∧
      weilEncoding.ρ (weilEncoding.enc 1 8 9) = Real.log ((rad (1 * 8 * 9) : ℕ) : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [weilEncoding.height_eq 1 8 9 one_pos (by norm_num) rfl (Nat.coprime_one_left 8)]
    norm_num
  · exact weilEncoding.floor_eq 1 8 9 one_pos (by norm_num) rfl (Nat.coprime_one_left 8)

/-- `ProductFormulaRoute` is exactly as strong as abc: it implies abc
(`abc_of_productFormulaRoute`), and abc gives `(H)` on the Weil encoding, which
gives the route (`productFormulaRoute_of_heightHypothesis`). So the route is an
exact reformulation, not a weaker or stronger target. -/
theorem productFormulaRoute_iff_abc : ProductFormulaRoute ↔ AbcConjecture :=
  ⟨abc_of_productFormulaRoute, fun habc =>
    productFormulaRoute_of_heightHypothesis weilEncoding
      (weil_heightHypothesis_iff_abc.mpr habc)⟩

end ShtukaHeight.Reductions
