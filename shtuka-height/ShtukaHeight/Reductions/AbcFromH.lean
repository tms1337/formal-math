/-
Copyright (c) 2026. Released under Apache 2.0.
-/
import ShtukaHeight.Conjecture.Statements
import ShtukaHeight.Conjecture.Radical
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Node N1 — the reduction  abc ⟸ (H)

The honest spine of the shtuka/δ-index framework.  We define an `AbcEncoding`
interface — an embedding of abc-triples into a carrier `S` with height `h` and
radical-floor `ρ` matching `log c` and `log rad(abc)` — and prove:

  `abc_of_heightHypothesis : AbcEncoding → HeightHypothesis h ρ → AbcConjecture`.

This is a genuine, gap-free *reduction*.  It does **not** prove abc: the height
hypothesis `(H)` rides as an explicit, un-discharged hypothesis (proving it is
exactly proving abc, summary §6).  To show the interface is not where the
difficulty lies, `heightHypothesis_trivial_false` exhibits a trivial encoding on
which `(H)` is outright false — so `(H)` carries the entire weight.

Axioms: the standard three.
-/

namespace ShtukaHeight.Reductions

open ShtukaHeight.Conjecture

/-- **Interface** (bundling S1+S2+S3): an encoding of abc-triples into a carrier
`S` with height `h` and radical-floor `ρ`, matching `log c` and `log rad(abc)` on
every valid triple. -/
structure AbcEncoding where
  /-- The carrier. -/
  S : Type*
  /-- Height function. -/
  h : S → ℝ
  /-- Radical-floor function. -/
  ρ : S → ℝ
  /-- Encoding of a triple `(a,b,c)` into the carrier. -/
  enc : ℕ → ℕ → ℕ → S
  /-- Height of an encoded triple is `log c`. -/
  height_eq : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      h (enc a b c) = Real.log (c : ℝ)
  /-- Radical-floor of an encoded triple is `log rad(abc)`. -/
  floor_eq : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      ρ (enc a b c) = Real.log (rad (a * b * c) : ℝ)

/-- **Exp/log bridge.**  A log-linear upper bound exponentiates to the abc shape
`x ≤ e^C · r^(1+ε)`. -/
theorem exp_log_bridge {x r ε C : ℝ} (hx : 0 < x) (hr : 0 < r)
    (hlog : Real.log x ≤ (1 + ε) * Real.log r + C) :
    x ≤ Real.exp C * r ^ (1 + ε) := by
  rw [← Real.exp_log hx]
  calc Real.exp (Real.log x)
      ≤ Real.exp ((1 + ε) * Real.log r + C) := Real.exp_le_exp.mpr hlog
    _ = Real.exp ((1 + ε) * Real.log r) * Real.exp C := by rw [Real.exp_add]
    _ = r ^ (1 + ε) * Real.exp C := by
        rw [mul_comm (1 + ε) (Real.log r), ← Real.rpow_def_of_pos hr]
    _ = Real.exp C * r ^ (1 + ε) := by ring

/-- **N1 — abc from (H).**  Given an `AbcEncoding`, the height hypothesis `(H)`
on that carrier implies the abc conjecture.  `(H)` is NOT proved here; it is the
explicit hypothesis `H`. -/
theorem abc_of_heightHypothesis (E : AbcEncoding)
    (H : HeightHypothesis E.h E.ρ) : AbcConjecture := by
  intro ε hε
  obtain ⟨C, hC⟩ := H ε hε
  refine ⟨Real.exp C, ?_⟩
  intro a b c ha hb hsum hcop
  have key := hC (E.enc a b c)
  rw [E.height_eq a b c ha hb hsum hcop, E.floor_eq a b c ha hb hsum hcop] at key
  have hcpos : 0 < (c : ℝ) := by
    have : 0 < c := by omega
    exact_mod_cast this
  have hradpos : 0 < (rad (a * b * c) : ℝ) := by
    exact_mod_cast rad_pos (a * b * c)
  exact exp_log_bridge hcpos hradpos key

/-- A trivial encoding into `ℝ × ℝ` (height = first coord, floor = second).
Witness that `AbcEncoding` is inhabited — the interface by itself is vacuous. -/
noncomputable def trivialEncoding : AbcEncoding where
  S := ℝ × ℝ
  h := Prod.fst
  ρ := Prod.snd
  enc := fun a b c => (Real.log (c : ℝ), Real.log (rad (a * b * c) : ℝ))
  height_eq := by intro a b c _ _ _ _; rfl
  floor_eq := by intro a b c _ _ _ _; rfl

/-- **The interface alone carries no content.**  On the trivial encoding the
height hypothesis `(H)` is outright false — so in `abc_of_heightHypothesis` the
entire difficulty lives in `(H)`, not in the encoding. -/
theorem heightHypothesis_trivial_false :
    ¬ HeightHypothesis trivialEncoding.h trivialEncoding.ρ := by
  intro H
  obtain ⟨C, hC⟩ := H 1 (by norm_num)
  have key := hC (C + 2, 0)
  simp only [trivialEncoding] at key
  linarith

end ShtukaHeight.Reductions

#print axioms ShtukaHeight.Reductions.exp_log_bridge
#print axioms ShtukaHeight.Reductions.abc_of_heightHypothesis
#print axioms ShtukaHeight.Reductions.heightHypothesis_trivial_false
