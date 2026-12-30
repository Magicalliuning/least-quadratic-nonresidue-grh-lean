# Vinogradov's Least Quadratic Nonresidue Conjecture via GRH (`B09`)

Self-contained pure-Mathlib Lean 4 (`v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`) formalization proving Vinogradov's least quadratic nonresidue conjecture from the Generalized Riemann Hypothesis for Dirichlet $L$-functions.

- **Target statement**: `LeastQuadraticNonresidue.leastQuadNonresidue_lt_rpow` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/Wikipedia/LeastQuadraticNonresidue.lean`, with verbatim `Nat.leastNonresidue` from `FormalConjecturesForMathlib/NumberTheory/LeastNonresidue.lean`).
- **Upstream GRH formalization**: `lsernau/grh-lean` (`72fead102f663d5c7a407964a13dc0cf9d977207`, `grh-compact/src/Statements.lean`: `DirichletLNonvanishingRightOfHalf`, proved unconditionally by `grh-compact/src/Main.lean`: `LFunction_ne_zero_of_half_lt_re`, independently audited PASS at [`https://math.mit.edu/~drew/shortgrh/`](https://math.mit.edu/~drew/shortgrh/)).

## Proof Overview

Following the [`~drew/bridges/`](https://math.mit.edu/~drew/bridges/) convention, `GRHDownstream.DirichletLNonvanishingRightOfHalf` states the exact upstream `Statements.DirichletLNonvanishingRightOfHalf` signature (checked definitionally equal via `rfl` against compiled `Statements.olean`) as an explicit `Prop` hypothesis, with zero custom axioms.

1. **`GRHDownstream/ComplexBounds.lean`**: Borel–Carathéodory inequality, Cauchy derivative estimate on disks, and Hadamard three-circles theorem.
2. **`GRHDownstream/DirichletLBounds.lean`**: Abel summation bounds on $L(s, \chi)$, holomorphic logarithm of $L(s, \chi)$ right of $\operatorname{Re}(s) = 1/2$ under GRH, Littlewood-type bounds on $|L'/L(\sigma, \chi)| \ll \log\log q$, and unified two-sided bounds
   $$c_1 / \log\log q \le \|L(\sigma, \chi)\| \le c_2 \log\log q \quad \text{for } \sigma \in [1, \min(2, 1 + 1/\log\log q)].$$
3. **`GRHDownstream/B09_LeastQuadraticNonresidue.lean`**: Compares $\zeta(\sigma)$ with $L(\sigma, \chi_p)$ for the Legendre character $\chi_p$ modulo an odd prime $p$ at $\sigma = 1 + 1/\log\log p$. If $n(p) \ge p^\varepsilon$, then $\chi_p(n) = 1$ for all $1 \le n < p^\varepsilon$, forcing $L(\sigma, \chi_p) \ge \zeta(\sigma) - 2 \sum_{n \ge p^\varepsilon} n^{-\sigma}$, which contradicts the Littlewood upper bound $L(\sigma, \chi_p) \ll \log\log p$ for sufficiently large $p$.
4. **`Audit.lean`**: Exposes `Audit.leastQuadNonresidue_lt_rpow` with the verbatim `formal-conjectures` target signature and enforces `#guard_msgs in #print axioms` strictly to `[propext, Classical.choice, Quot.sound]`.

## Verification

Run `./replay.sh` (or `lake build GRHDownstream Audit && lake env lean -DwarningAsError=true -DautoImplicit=false Audit.lean`). All modules compile against pure Mathlib `56a00585` with `-DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`, zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms.
