/-
Copyright (c) 2026. Released under Apache 2.0.
-/
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Open statements, recorded as propositions (NOT proved)

Everything in this file is a `def ... : Prop`.  A `def : Prop` names a
proposition; it ASSERTS nothing and is PROVED nowhere.  This is the honest way
to carry an open conjecture in Lean without `sorry` and without `axiom`: the
compiler cannot mistake a `def : Prop` for a theorem.

None of these is implied by anything in this project.  In the shtuka/δ-index
summary they are:
  * `HeightHypothesis` — the central hypothesis (H)              [OPEN]
  * `AbcConjecture`    — shadow 1 of 8, an evaluation of (H)      [OPEN]

The eight shadows, BSD, Bombieri–Lang, Hall and Pillai would be added here the
same way (each a `def : Prop`), never as `theorem`s, until and unless a genuine
gap-free proof exists.
-/

namespace ShtukaHeight.Conjecture

/-- Radical of `n`: the product of its distinct prime factors.  A `def`, fully
gap-free; used only to *state* `AbcConjecture`. -/
def rad (n : ℕ) : ℕ := n.primeFactors.prod id

/-- **CONJECTURE (unproved).**  The abc conjecture as a proposition.  Carried as
`def : Prop`; asserted nowhere. -/
def AbcConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ C * (rad (a * b * c) : ℝ) ^ (1 + ε)

/-- **CONJECTURE (unproved).**  The shape of the central height hypothesis (H),
parametrized by an abstract height `h` and radical-floor `ρ` on a carrier `S`.
Carried as `def : Prop`; asserted nowhere.  (The genuine `S = Sht(Spec ℤ)` is
itself open — summary §6, S1 — so only the shape is recorded.) -/
def HeightHypothesis {S : Type*} (h ρ : S → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ s : S, h s ≤ (1 + ε) * ρ s + C

end ShtukaHeight.Conjecture
