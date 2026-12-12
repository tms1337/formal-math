# Defects found in the Gemini 4-Level NDD abc blueprint

## 1. Direction error in Step 4
Gemini combines the product-formula equality sum_v log||alpha||_v = 0 with
two UPPER bounds: sum_{v|inf} log||Phi||_v <= H_arch ~ m log c, and
sum_{v nmid inf} log||Phi_theta||_v <= -H_div ~ -m(1-eps') log rad.
Adding, 0 = (arch) + (finite) <= m log c - m(1-eps') log rad. That reads
m(1-eps') log rad <= m log c, a LOWER bound on log c (the trivial direction,
radical is at most c-ish). abc needs an upper bound on log c, so Step 4 as
written proves nothing in the abc direction. The correct chain is
log c <= pos = neg <= (1+eps) log rad + C, with an archimedean lower bound
and a non-archimedean upper bound.

## 2. Phi / Phi_theta conflation
The archimedean estimate is for the untwisted Phi, the finite-place estimate
for the Selmer-twisted Phi_theta. The product formula holds for ONE global
nonzero element; Phi and Phi_theta are different sections, so
sum_{v|inf} log||Phi||_v + sum_{v nmid inf} log||Phi_theta||_v is not a sum
over all places of a single section and need not be 0. The twist must be built
into the one global section before any bound is proved, which then forces the
archimedean bound to be re-established for it.

## 3. Hidden assumption Err/m -> 0
The unquantified Err(m,eps) and the step "choose m large so Err/m <= log K_eps"
presuppose Err(m,eps) = o(m) uniformly in the triple. That is precisely the
non-archimedean upper bound neg <= (1+eps) log rad + C, i.e. abc itself.
Taking m large cannot create it; if Err grows linearly in m (as an honest
count of the twisting cost typically does), dividing by m leaves a
constant-size loss that destroys the (1+eps) exponent.
