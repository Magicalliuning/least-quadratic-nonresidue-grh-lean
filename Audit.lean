import GRHDownstream.B09_LeastQuadraticNonresidue

/-!
# Verbatim Statement & Axiom Audit for Vinogradov's Least Quadratic Nonresidue Conjecture (B09)

Verifies exact signature alignment with:
- `FormalConjecturesForMathlib/NumberTheory/LeastNonresidue.lean` (`Nat.leastNonresidue`)
- `FormalConjectures/Wikipedia/LeastQuadraticNonresidue.lean`
  (`LeastQuadraticNonresidue.leastQuadNonresidue_lt_rpow`)
- `lsernau/grh-lean` (`grh-compact/src/Statements.lean`: `DirichletLNonvanishingRightOfHalf`)

and guards `#print axioms` strictly to `[propext, Classical.choice, Quot.sound]`.
-/

namespace Audit

/-- Exact sanity check from `FormalConjecturesForMathlib/NumberTheory/LeastNonresidue.lean`:
`2` is the least quadratic nonresidue modulo `3`. -/
theorem leastNonresidue_two_three : Nat.leastNonresidue 2 3 = 2 := by
  have h2 : 2 ∈ {n : ℕ | 0 < n ∧ ¬ ∃ x : ZMod 3, x ^ 2 = (n : ZMod 3)} :=
    ⟨by norm_num, by decide⟩
  refine le_antisymm (Nat.sInf_le h2) (le_csInf ⟨2, h2⟩ ?_)
  rintro n ⟨hn, hn'⟩
  by_contra h
  push Not at h
  have h1 : n = 1 := by omega
  subst h1
  exact hn' ⟨1, by decide⟩

/-- Exact statement of `LeastQuadraticNonresidue.leastQuadNonresidue_lt_rpow` from
`google-deepmind/formal-conjectures`, parameterized by the verbatim GRH hypothesis
`DirichletLNonvanishingRightOfHalf` matching `lsernau/grh-lean` (`grh-compact/src/Statements.lean`). -/
theorem leastQuadNonresidue_lt_rpow
    (hGRH : GRHDownstream.DirichletLNonvanishingRightOfHalf)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p in Filter.atTop, p.Prime → p ≠ 2 → (Nat.leastNonresidue 2 p : ℝ) < (p : ℝ) ^ ε :=
  LeastQuadraticNonresidue.leastQuadNonresidue_lt_rpow_of_GRH hGRH ε hε

/-- info: 'Audit.leastQuadNonresidue_lt_rpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms leastQuadNonresidue_lt_rpow

end Audit
