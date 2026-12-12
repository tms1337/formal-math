/-
Copyright (c) 2026. Released under Apache 2.0.
-/
import ShtukaHeight.Shadows.AbcAlmostAll

/-!
# abc for almost all triples, with a threshold depending on `c`

Variant of `card_exceptions_le` where the threshold is `f c` for a monotone `f`.
Pairs with `a + b < L` fit in the box `(0, L]²`; the rest have `f L ≤ f (a + b)`
and so are exceptions for the fixed threshold `f L`.  Hence

  `#exceptions ≤ L² + 2 N² / (⌊√(f L)⌋ + 1)`.
-/

namespace ShtukaHeight.Shadows

open ShtukaHeight.Conjecture Finset

/-- Exceptional coprime pairs for the `c`-dependent threshold `f c`. -/
def exceptionPairsFn (N : ℕ) (f : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  ((Ioc 0 N) ×ˢ (Ioc 0 N)).filter (fun p => p.1 + p.2 ≤ N ∧ Nat.Coprime p.1 p.2 ∧
    f (p.1 + p.2) * rad (p.1 * p.2 * (p.1 + p.2)) < p.1 + p.2)

theorem exceptionPairsFn_subset (N L : ℕ) (f : ℕ → ℕ) (hf : Monotone f) :
    exceptionPairsFn N f ⊆ (Ioc 0 L ×ˢ Ioc 0 L) ∪ exceptionPairs N (f L) := by
  intro p hp
  simp only [exceptionPairsFn, mem_filter, mem_product, mem_Ioc] at hp
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6, h7⟩ := hp
  rcases lt_or_ge (p.1 + p.2) L with hlt | hge
  · apply mem_union_left
    simp only [mem_product, mem_Ioc]
    omega
  · apply mem_union_right
    simp only [exceptionPairs, mem_filter, mem_product, mem_Ioc]
    refine ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6, ?_⟩
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (hf hge)) h7

theorem card_exceptionsFn_le (N L : ℕ) (f : ℕ → ℕ) (hf : Monotone f) :
    ((exceptionPairsFn N f).card : ℝ) ≤
      (L : ℝ) ^ 2 + 2 * (N : ℝ) ^ 2 / ((Nat.sqrt (f L) + 1 : ℕ) : ℝ) := by
  have hsub := card_le_card (exceptionPairsFn_subset N L f hf)
  have hun := card_union_le (Ioc 0 L ×ˢ Ioc 0 L) (exceptionPairs N (f L))
  rw [card_product, Nat.card_Ioc, Nat.sub_zero] at hun
  have h : ((exceptionPairsFn N f).card : ℝ) ≤
      ((L * L : ℕ) : ℝ) + ((exceptionPairs N (f L)).card : ℝ) := by
    exact_mod_cast hsub.trans hun
  have h2 := card_exceptions_le N (f L)
  push_cast at h
  nlinarith [h, h2]

end ShtukaHeight.Shadows
