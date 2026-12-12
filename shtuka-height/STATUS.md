# ShtukaHeight — honest status

Bar for this project: a `theorem` is kept **only** if it is gap-free — no `sorry`,
no added `axiom`, not vacuously true — and `#print axioms` shows exactly
`propext, Classical.choice, Quot.sound`. Open conjectures are carried as
`def : Prop` (they assert nothing) and are never written as `theorem`s.

| Object | Kind | Status | File | Verified |
|---|---|---|---|---|
| `height_guided_bound` | theorem | PROVED (rearrangement) | Core/ConditionalBound.lean | ✓ [propext, Classical.choice, Quot.sound] |
| `height_guided_bound_sat` | theorem | PROVED (non-vacuity) | Core/ConditionalBound.lean | ✓ same three |
| `finite_quadratic_height_vanishes` | theorem | PROVED (obstruction) | Negative/NoFiniteFieldHeight.lean | ✓ same three |
| `no_nontrivial_witness` | theorem | PROVED (non-vacuity) | Negative/NoFiniteFieldHeight.lean | ✓ same three |
| `AbcConjecture` | def : Prop | OPEN — stated, not asserted | Conjecture/Statements.lean | n/a |
| `HeightHypothesis` | def : Prop | OPEN — stated, not asserted | Conjecture/Statements.lean | n/a |

Not present (would require assumptions or absent Mathlib objects, so they do NOT
meet the bar and are deliberately omitted rather than stubbed):
abc as a theorem, (H), the eight shadows, BSD, Bombieri–Lang, Hall, Pillai,
HN/Bost slope inequalities, Néron–Tate height, `abc ⟺ δ-index`, `Sht(Spec ℤ)`.

REFUTED in the summary, kept refuted (not re-attempted): canonical height over
𝔽_p (contradicted by `finite_quadratic_height_vanishes`), the ECDLP/secp256k1/
BN254 claims, the "flow P1..P4 reduces M" picture.

Build: `cd shtuka-height && lake exe cache get && lake build`. Audit:
`lake build ShtukaHeight.Audit.Axioms` (prints the axiom list per theorem).
