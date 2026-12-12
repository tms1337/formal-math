# Sorry ledger

Empty. The project contains no `sorry`, no `admit`, and no `axiom` declarations.

Verified by `#print axioms` (see `ShtukaHeight/Audit/Axioms.lean`): every theorem
depends on exactly `[propext, Classical.choice, Quot.sound]` — the three standard
Lean axioms — and nothing else (no `sorryAx`).

Build: Lean 4.33.1, Mathlib v4.33.1 (rev 0df444a360eaa60ab8c11dca51a86af692955474).
