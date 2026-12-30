# Vinogradov's Least Quadratic Nonresidue Conjecture under GRH (`B09`)

Self-contained pure-Mathlib Lean 4 (`v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`) formalization proving Vinogradov's least quadratic nonresidue conjecture conditionally on the Generalized Riemann Hypothesis for Dirichlet $L$-functions.

- **Challenge statement**: [`Challenge.lean`](Challenge.lean) states `LeastQuadraticNonresidue.leastQuadNonresidue_lt_rpow_of_GRH`, matching `LeastQuadraticNonresidue.leastQuadNonresidue_lt_rpow` and `Nat.leastNonresidue` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/Wikipedia/LeastQuadraticNonresidue.lean`), explicitly conditioned on `GRHDownstream.DirichletLNonvanishingRightOfHalf`.
- **Upstream GRH alignment**: `GRHDownstream.DirichletLNonvanishingRightOfHalf` is definitionally equal (`rfl`) to `DirichletLNonvanishingRightOfHalf` in `lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207` (`grh-compact/src/Statements.lean`), proved unconditionally by `LFunction_ne_zero_of_half_lt_re` in `grh-compact/src/Main.lean` and independently audited at [`https://math.mit.edu/~drew/shortgrh/`](https://math.mit.edu/~drew/shortgrh/).

## Proof Architecture

1. **`GRHDownstream/ComplexBounds.lean`**: Borel–Carathéodory inequality, Cauchy derivative estimate on disks, and Hadamard three-circles theorem.
2. **`GRHDownstream/DirichletLBounds.lean`**: Abel summation bounds on $L(s, \chi)$, holomorphic logarithm of $L(s, \chi)$ right of $\operatorname{Re}(s) = 1/2$ under GRH, Littlewood-type bounds on $|L'/L(\sigma, \chi)| \ll \log\log q$, and unified two-sided bounds $c_1 / \log\log q \le \|L(\sigma, \chi)\| \le c_2 \log\log q$ on $\sigma \in [1, \min(2, 1 + 1/\log\log q)]$.
3. **`GRHDownstream/B09_LeastQuadraticNonresidue.lean`**: Compares $\zeta(\sigma)$ with $L(\sigma, \chi_p)$ for the Legendre character $\chi_p$ modulo an odd prime $p$ at $\sigma = 1 + 1/\log\log p$, deriving a contradiction to the Littlewood upper bound if $n(p) \ge p^\varepsilon$.
4. **`Challenge.lean` / `Solution.lean` / `comparator.json`**: Palomar-compliant Challenge/Solution pair verified by `lake comparator` with Lean's kernel, `nanoda_bin`, and `con-ron`.

## Verification

```bash
python3 scripts/check-lean-sources.py
./scripts/verify-comparator.sh
```

All `.lean` files use Lean's `module` system, compile with `-DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`, and depend strictly on `[propext, Quot.sound, Classical.choice]`.
