# Harness prompt — abstraction layer + proving system for the Zeta23 family of results

Copy everything below the line into a Claude Code (or similar) session opened at the repository root.

---

You are working in `tms1337/formal-math`, subdirectory `zeta23/` (Lean 4 `v4.33.0-rc2`, Mathlib pinned in
`zeta23/lake-manifest.json`). Every path below is relative to `zeta23/` unless it starts with `docs/`.
Build only from inside `zeta23/` (`lake build <Module>`); never edit `Challenge*.lean`, `ChallengeDeps*.lean`
or `comparator*.json` (trusted surface). Doc-only work goes under `docs/zeta23-abstractions/` at the repo root
(changes inside `zeta23/` trigger the full Lean CI).

## Goal

Build an **abstraction layer and a generic proving system** for the class of theorems
"a positive proportion c of the zeros of F are simple / distinct / on the critical line" obtained by the
Alpöge–Furman rank–trace method, such that each of the 17 Palomar statements (`Challenge.lean`: Theorems
A–E for ζ and L(s,χ)) and the 6 ξ′ statements (`Challenge/XiPrime.lean`) is recovered as an **instance**
of the generic system, not as a separate proof. The route is the coefficient-family route: a `ZeroConfig`
plus a T-indexed coefficient family satisfying (H1)–(H3) (the hypotheses of
`Zeta23.XiPrime.CoeffFamily.Hyps`, `Zeta23/XiPrime/Statement.lean`), with **(H2)** — the T-uniform
mean-square bound Σ_{N≤x}|c_N|² ≤ C·x·l(T)² — as the hypothesis that defines the class.

## Step 0 — load context (read, do not write)

Read, in this order, and keep notes keyed by paper label (`[prop:EF]`, `[lem:ranktrace]`, …):
1. `README.md` §"What is proved", §"Layout of the proof development"; `Challenge.lean`; `Solution.lean`.
2. The abstraction layer that already exists:
   `Zeta23/Defs.lean` (`ZeroConfig`, counting functions, `Params`, `Gz`/`Gp`, tilde/hat units),
   `Zeta23/Hypotheses.lean` (`PaperInputs`: H-EF, H-RvM, H-cheb, H-MV, H-Γ),
   `Zeta23/Assembly/Inputs.lean` (`BlockInputs`, `TailInputs`), `Zeta23/Assembly/Certificate.lean`
   and `CertificateC3.lean` (`count_certificate`, c = 2 / c = 3), `Zeta23/Assembly.lean` lines 1–120 and
   `thmA_abstract`, `Zeta23/ZeroSide.lean` (`ZeroBlockData`), `Zeta23/ZeroSide/Mult.lean`,
   `Zeta23/LinAlg/RankTrace.lean` (header), `Zeta23/PrimeSideTemp.lean` (`TracesBounds`),
   `Zeta23/ThmD/Functional.lean` (`cStar`, `vStar`, `cFun`).
3. The instances: `Zeta23/Main.lean`, `Zeta23/Final.lean`, `Zeta23/FinalMult.lean`, `Zeta23/ThmD/Final.lean`,
   `Zeta23/ThmE/Hypotheses.lean` (`PaperInputsChi`), `Zeta23/ThmE/Final.lean`, `Zeta23/ThmDE/Final.lean`.
4. The coefficient-family route (the most general one in the tree):
   `Zeta23/XiPrime/Statement.lean` (`CoeffFamily`, `CoeffFamily.Hyps` = (H1)–(H3), `XiEF`,
   `XiTraceTransfer`, `CoeffMoments`, `GzMoments`, `WindowProfile`, headline Props),
   `Zeta23/XiPrime/Assembly.lean`, `Zeta23/XiPrime/Final.lean`, `Zeta23/XiPrime/Coeff/Upper.lean` (where
   (H1),(H2) are proved for ξ′), `Zeta23/XiPrime/PrimeSide/Concrete.lean` line ~144 (where (H2) is consumed).
5. `docs/zeta23-abstractions/CONTEXT.md` — the abstractions, the theorem matrix and the layer plan already
   drafted. Correct it where the code disagrees; the code wins.

## Step 1 — abstractions (formal + intuition + why)

For each concept below write three paragraphs: **Formal** (the exact Lean signature, file:line),
**Intuition** (one picture, two sentences), **Why** (what breaks without it; which theorems need it).
Concepts: ZeroConfig · counting functionals and the ε-form · Params/window/taper and height-indexed
families · the two faces of the Gram matrix (zero side / prime side) and the hat/tilde units · the
hypothesis-bundle pattern (Prop structures, never axioms) · the zero-side block structure and the
rank–trace inequality with parameter c · the two prime-side moments and the constant κ · the certificate
and the λ→1⁻ / sup-over-windows wrapper · the seam (Mathlib function → ZeroConfig) · the coefficient
family and (H1)–(H3). Update `CONTEXT.md` §1.

## Step 2 — every theorem as a variation

Fill/verify the matrix in `CONTEXT.md` §2: each of the 23 statements = (family F, window W, count & c,
range R) with the constant derived from κ alone (simple/on-line ∝ 2 − κ, distinct ∝ (3 − κ)/2).
For each row name the Lean theorem it delegates to and which hypothesis bundle discharges it.

## Step 3 — H2 (partial discussion, keep it honest)

State (H2) exactly as in `CoeffFamily.Hyps`, list every consumer (grep `.H2`), explain why ζ's
`cheb1d` (Σ Λ(n)² ≪ x log x) is a *strictly stronger* instance, and what the class
"coefficient families with (H1)–(H3)" buys: which steps of the pipeline are family-independent given
(H1)–(H3) and which still mention ξ′ or ζ. Record open questions; do not resolve them by assertion.
If the user supplies their own notes on "h2" (pasted from an external chat), reconcile with them first.

## Step 4 — architecture: layers for parallel work

Propose (then, on approval, create) a new library `Zeta23/Generic/` with the layer structure in
`CONTEXT.md` §3: L0 LinAlg (exists, reuse) · L1 ZeroSide over `ZeroConfig` (exists, reuse) ·
L2 `CoeffFamily` + (H1)–(H3) + window → `CoeffMoments` (generic prime side) ·
L3 explicit formula + transfer interfaces (`EF`, `Transfer` Props per family) · L4 `Certificate`
(exists: `count_certificate*`) · L5 `Instances/{Zeta,Dirichlet,XiPrime,HardyW}` each = seam + coefficient
family + discharge of (H1)–(H3) · L6 `Headlines` = the 23 statements re-derived. Rules: every module ≤ 400
lines, one `structure`/`def` interface per module boundary, no `sorry` outside a clearly named
`Generic/Interfaces/*.lean` during development, every interface documented with the paper label. Produce a
dependency DAG and a work-package list where each package touches one module and can be built with
`lake build Zeta23.Generic.<Module>` independently.

## Step 5 — stop and report

Do not start proving. Report: corrections made to `CONTEXT.md`, the DAG, the work packages, and the
three biggest risks. Then ask what to do next.
