# NDD architecture for abc: corrected, direction-checked skeleton

**Status: NOT a proof of abc.** The abc conjecture is open. This note keeps the
four-level (L0-L3) skeleton of the Gemini blueprint, fixes its direction error,
and isolates the single input that carries the full strength of abc.

Target: for coprime positive integers a+b=c and every eps>0 there is C_eps with

    log c  <=  (1+eps) log rad(abc) + C_eps.

## Conventions

Fix one global object: a nonzero section Phi (one section, one field) of an
auxiliary line bundle attached to x = a/c in P^1(Q) \ {0,1,inf}, defined over a
number field E with places M_E. Normalise local norms so the product formula
reads

    sum_{v in M_E} log ||Phi||_v = 0.            (PF)

Define

    pos := sum_{v | inf} log ||Phi||_v           (archimedean contribution)
    neg := - sum_{v nmid inf} log ||Phi||_v      (non-archimedean contribution)

(PF) is exactly **pos = neg**. Everything below is about which side we can
bound, and in which direction.

The required chain, an UPPER bound on log c, is

    log c  <=(A)  pos  =(PF)  neg  <=(B)  (1+eps) log rad + C.

---

## L0. Carrier and spectrum lift

**Rigorous.**
- x = a/c lies in P^1(Q) \ {0,1,inf} when a,b,c are nonzero coprime with a+b=c.
- The Weil height h(x) = log max(|a|,|c|) = log c (a,c coprime) is well defined,
  and heights are invariant under finite extension (normalised by [E:Q]).
- Theta functions, CM elliptic curves and their period lattices exist and have
  classical transformation laws; choosing a CM curve over a number field E is a
  legitimate construction.
- The scale parameter X = log c is just a name for the height of the point.

**Assumed.**
- That a specific CM curve / theta datum can be attached to *every* abc triple
  so that the resulting section Phi is nonzero, is defined over a field of
  controlled degree, and has controlled bad reduction. No such uniform
  construction is established. (Compare Belyi-map or Frey-curve routes; each
  loses control somewhere.)
- That the "spectrum lift" preserves enough information that rad(abc) appears
  as the non-archimedean ramification data of Phi. This is the link that makes
  step (B) even meaningful, and it is unproved.

## L1. Smooth ramps and column lattices

**Rigorous.**
- Replacing a floor count floor(u) by a smooth ramp (u-1)_+ is an elementary
  analytic regularisation; the ramp is Lipschitz and dominated by u.
- Spreading a rank-r lattice map over m theta lifts and averaging is a legal
  operation on sections (tensor-power / symmetric-power style); degrees add.
- The CM-derivative quantities A_n = 2^n T_n / T_0^(n+1) are well-defined
  whenever T_0 != 0.

**Assumed.**
- That the averaged slopes stay uniformly controlled in m, with errors that do
  not grow like m*log c. This is where an honest error term enters; it is
  *not* shown to be o(m).
- That the smoothing costs only O(1) or o(m) relative to the exact floor
  counts, uniformly in the triple.

## L2. Archimedean size versus non-archimedean divisibility

Two bounds, one for each side of (PF). They must be about the SAME section Phi.

**Rigorous.**
- A *lower* bound on archimedean size, log c <= pos (step A), is the
  comparatively accessible half: it says Phi is not too small at the
  archimedean places because the point x has large height. Of the shape
  "nonvanishing section plus height of the base point forces archimedean mass
  of order m log c"; this is a transcendence/Liouville-type statement, and in
  Vojta-style arguments it comes from Dyson/Roth-type control.
- Any *upper* bound on pos, or lower bound on neg, is the *wrong* direction
  for abc (see DEFECTS-FOUND.md) and is not used.

**Assumed.**
- (A) itself, with explicit constants, is asserted not proved here: it needs the
  nonvanishing and the lower-size estimate for the specific Phi of L0/L1.
- (B) neg <= (1+eps) log rad + C: an UPPER bound on the non-archimedean part.
  Phi has to be *small-denominator*: its finite-place contribution must be
  controlled by the primes dividing abc only, with total weight at most
  (1+eps) times log rad. Local twists (Galois/Selmer fit) may be used to
  engineer this, but **only if the twisted section is the section entering
  (PF)**. Using Phi at infinity and a twist Phi_theta at finite places mixes two
  different sections and breaks (PF); the twist must be absorbed into the
  definition of the single global Phi from the start. How to do this while
  keeping (A) is open.
- **(B) is the single abc-strength input.** No cancellation makes it free.

## L3. Product-formula bridge and optimisation

**Rigorous.**
- (PF) is an identity for any nonzero element of a number field (artin
  product formula, normalised absolute values). Hence **pos = neg**, exactly,
  for the one global Phi.
- Consequence (pure logic): if (A) and (B) hold with errors E_A(m), E_B(m)
  after taking m-th powers, then

      m log c - E_A(m)  <=  pos  =  neg  <=  m (1+eps) log rad + E_B(m),

  and dividing by m gives
  log c <= (1+eps) log rad + (E_A(m)+E_B(m))/m.

**Assumed.**
- That (E_A(m)+E_B(m))/m can be made <= log K_eps (or at least bounded by a
  constant depending only on eps) by choosing m large. This is equivalent to
  Err(m,eps) = o(m), and it is *not* a free optimisation: Err contains the
  unproved bound (B). Choosing m large only helps if Err is already sublinear
  in m, uniformly over all triples.

---

## Corrected Step 4 (replacing Gemini's)

Apply (PF) once, to one global nonzero section Phi. Then

    log c  <=  pos  =  neg  <=  (1+eps) log rad + C.

- First <= (A): archimedean *lower* bound on size. Accessible half.
- = : product formula. Exact; this is all the product formula contributes.
- Second <= (B): upper bound on the non-archimedean / radical contribution.
  **Single abc-strength input; equivalent to Err(m,eps) = o(m).**

## Direction-check table

Chain under test: `log c <= pos = neg <= (1+eps) log rad + C`.
Every row is read left-to-right in the direction that yields an UPPER bound
on log c.

| # | relation | direction | what it bounds | rigorous or assumed |
|---|----------|-----------|----------------|---------------------|
| 1 | log c <= pos | log c at most pos (pos is an upper bound for log c; i.e. pos is bounded BELOW by log c) | archimedean size from below | Assumed (accessible, not proved here) |
| 2 | pos = neg | equality, no direction | transfers a bound on neg to pos | Rigorous (product formula, single section) |
| 3 | neg <= (1+eps) log rad + C | neg at most radical bound | non-archimedean part from ABOVE | Assumed: this is abc |
| 4 | log c <= (1+eps) log rad + C | composition of rows 1,2,3 (transitivity: log c <= pos = neg <= RHS) | log c from ABOVE | Assumed (follows from 1 and 3 only) |
| 5 | (rejected) pos <= H_arch and neg >= H_div | would give H_div <= neg = pos <= H_arch, i.e. m(1-eps') log rad <= m log c | log c from BELOW | Rigorous logic, wrong direction; NOT used |

Consistency check performed after drafting: row 1 gives log c <= pos, row 2
swaps pos for neg, row 3 caps neg; chaining gives log c <= RHS, an upper bound
on log c, matching row 4. Row 5 is the only row pointing the other way, and
it is labelled as excluded. Table is internally consistent.

## Honest verdict

This is the correct Vojta-shaped skeleton: an archimedean lower bound, the
product-formula equality, and a non-archimedean upper bound chain into
log c <= (1+eps) log rad + C. It does **not** prove abc. The single
irreducible input is the non-archimedean bound neg <= (1+eps) log rad + C
(equivalently Err(m,eps) = o(m) uniformly in the triple), which is abc itself
in different clothing. The product formula contributes only the exact bridge
pos = neg, which converts the problem into bounding one side. Constructing a
single global section Phi for which both (A) and (B) hold is the open problem.
