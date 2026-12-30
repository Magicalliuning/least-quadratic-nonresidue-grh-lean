module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Lattice.Nat

/-!
# Vinogradov's Least Quadratic Nonresidue Conjecture under GRH

This Challenge states Vinogradov's least quadratic nonresidue conjecture
(`LeastQuadraticNonresidue.leastQuadNonresidue_lt_rpow` from
`google-deepmind/formal-conjectures`, `FormalConjectures/Wikipedia/LeastQuadraticNonresidue.lean`)
explicitly conditioned on the Generalized Riemann Hypothesis for Dirichlet $L$-functions
(`GRHDownstream.DirichletLNonvanishingRightOfHalf`, definitionally identical to
`DirichletLNonvanishingRightOfHalf` in `lsernau/grh-lean@72fead10`,
`grh-compact/src/Statements.lean`).

Every definition below is verbatim from `FormalConjecturesForMathlib/NumberTheory/LeastNonresidue.lean`
and `lsernau/grh-lean`, importing only canonical Mathlib.
-/

@[expose] public section

namespace Nat

/-- $n_k(p)$: the least positive integer which is not a $k$-th power residue modulo $p$.
For $k = 2$ and an odd prime $p$, this is the least positive quadratic nonresidue modulo $p$.
Verbatim definition from `FormalConjecturesForMathlib/NumberTheory/LeastNonresidue.lean`. -/
noncomputable def leastNonresidue (k p : ℕ) : ℕ :=
  sInf {n : ℕ | 0 < n ∧ ¬ ∃ x : ZMod p, x ^ k = (n : ZMod p)}

end Nat

namespace GRHDownstream

/-- The Generalized Riemann Hypothesis for Dirichlet $L$-functions in its right-half-plane
nonvanishing form: for every modulus $N \ge 1$ and every Dirichlet character $\chi \pmod N$,
$L(s, \chi) \ne 0$ whenever $\operatorname{Re}(s) > 1/2$ (except at the pole $s = 1$ of the
principal character). Definitionally equal (`rfl`) to `DirichletLNonvanishingRightOfHalf` in
`lsernau/grh-lean` (`grh-compact/src/Statements.lean`). -/
def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

end GRHDownstream

namespace LeastQuadraticNonresidue

/-- **Vinogradov's least quadratic nonresidue conjecture under GRH**:
Assuming `GRHDownstream.DirichletLNonvanishingRightOfHalf`, for every real $\varepsilon > 0$
and all sufficiently large primes $p \ne 2$, the least positive quadratic nonresidue
`Nat.leastNonresidue 2 p` satisfies $n(p) < p^\varepsilon$. -/
theorem leastQuadNonresidue_lt_rpow_of_GRH
    (hGRH : GRHDownstream.DirichletLNonvanishingRightOfHalf)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p in Filter.atTop, p.Prime → p ≠ 2 → (Nat.leastNonresidue 2 p : ℝ) < (p : ℝ) ^ ε := by
  sorry

end LeastQuadraticNonresidue
