module

public import GRHDownstream.DirichletLBounds
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Target B09: Vinogradov's least quadratic nonresidue conjecture under GRH

Matches the exact definition `Nat.leastNonresidue` from
`FormalConjecturesForMathlib/NumberTheory/LeastNonresidue.lean` and the exact theorem statement
`LeastQuadraticNonresidue.leastQuadNonresidue_lt_rpow` from
`FormalConjectures/Wikipedia/LeastQuadraticNonresidue.lean`.
-/

@[expose] public section


open Filter Topology Complex Real
open scoped BigOperators

namespace Nat

/-- Exact verbatim definition from `FormalConjecturesForMathlib/NumberTheory/LeastNonresidue.lean`. -/
noncomputable def leastNonresidue (k p : ℕ) : ℕ :=
  sInf {n : ℕ | 0 < n ∧ ¬ ∃ x : ZMod p, x ^ k = (n : ZMod p)}

end Nat

namespace LeastQuadraticNonresidue

open GRHDownstream

/-- For any odd prime `p`, the least quadratic nonresidue is strictly less than `p`. -/
private lemma leastNonresidue_two_lt_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Nat.leastNonresidue 2 p < p := by
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; exact hp2
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hchar
  have ha0 : a ≠ 0 := fun h ↦ ha (h ▸ IsSquare.zero)
  have hval_pos : 0 < a.val := Nat.pos_of_ne_zero (fun h ↦ ha0 ((ZMod.val_eq_zero a).mp h))
  have hmem : a.val ∈ {n : ℕ | 0 < n ∧ ¬ ∃ x : ZMod p, x ^ 2 = (n : ZMod p)} := by
    refine ⟨hval_pos, ?_⟩
    rintro ⟨x, hx⟩
    rw [ZMod.natCast_zmod_val] at hx
    exact ha ⟨x, by rw [← sq, hx]⟩
  exact lt_of_le_of_lt (Nat.sInf_le hmem) (ZMod.val_lt a)

/-- If `1 ≤ n < Nat.leastNonresidue 2 p` and `n < p` (for an odd prime `p`), then the Legendre
character satisfies `quadraticChar (ZMod p) n = 1`. -/
private lemma quadraticChar_eq_one_of_lt_leastNonresidue {p : ℕ} [Fact p.Prime]
    {n : ℕ} (hn0 : 0 < n) (hnp : n < p) (hn : n < Nat.leastNonresidue 2 p) :
    quadraticChar (ZMod p) (n : ZMod p) = 1 := by
  have hne0 : (n : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ n := (ZMod.natCast_eq_zero_iff n p).mp h
    exact absurd (Nat.le_of_dvd hn0 hdvd) (not_le.mpr hnp)
  rw [quadraticChar_one_iff_isSquare hne0]
  by_contra hnsq
  have hmem : n ∈ {m : ℕ | 0 < m ∧ ¬ ∃ x : ZMod p, x ^ 2 = (m : ZMod p)} := by
    refine ⟨hn0, ?_⟩
    rintro ⟨x, hx⟩
    exact hnsq ⟨x, by rw [← sq, hx]⟩
  exact not_le.mpr hn (Nat.sInf_le hmem)

/-- Complex-valued Legendre character mod an odd prime `p` is non-principal. -/
private lemma legendreDirichlet_ne_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ p) ≠ 1 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; exact hp2
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' hchar
  intro h1
  have hv := congrArg (fun (χ : DirichletCharacter ℂ p) ↦ χ (a : ZMod p)) h1
  simp only [MulChar.ringHomComp_apply, ha, eq_intCast, Int.cast_neg, Int.cast_one,
    MulChar.one_apply a.isUnit] at hv
  norm_num at hv

/-- Asymptotic helper: `log (log x) / log x → 0` as `x → ∞`. -/
private lemma tendsto_log_log_div_log :
    Tendsto (fun p : ℕ ↦ Real.log (Real.log (p : ℝ)) / Real.log (p : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (nhds 0) := by
    simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun p : ℕ ↦ Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact h1.comp h2

/-- **Vinogradov's least quadratic nonresidue conjecture (conditional on GRH)**:
from `DirichletLNonvanishingRightOfHalf`, for every `ε > 0`, eventually for all odd primes `p`,
`(Nat.leastNonresidue 2 p : ℝ) < (p : ℝ) ^ ε`. -/
theorem leastQuadNonresidue_lt_rpow_of_GRH (hGRH : DirichletLNonvanishingRightOfHalf)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p in atTop, p.Prime → p ≠ 2 → (Nat.leastNonresidue 2 p : ℝ) < (p : ℝ) ^ ε := by
  by_cases hε1 : 1 ≤ ε
  · filter_upwards [eventually_ge_atTop 3] with p hp3 hp hp2
    have : Fact p.Prime := ⟨hp⟩
    have hlt : (Nat.leastNonresidue 2 p : ℝ) < (p : ℝ) := by
      exact_mod_cast leastNonresidue_two_lt_prime hp2
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
    exact lt_of_lt_of_le hlt (by simpa using Real.rpow_le_rpow_of_exponent_le hp1 hε1)
  · push Not at hε1
    obtain ⟨c₁, c₂, _, hc₂_pos, hLitt⟩ := littlewood_LFunction_bounds_of_GRH hGRH
    have h_ratio := tendsto_log_log_div_log
    have h_ev1 : ∀ᶠ p : ℕ in atTop,
        Real.log (Real.log (p : ℝ)) / Real.log (p : ℝ) < min (ε / 3) (ε / (10 * c₂)) :=
      h_ratio.eventually (Iio_mem_nhds (lt_min (by positivity) (by positivity)))
    have h_ev2 : ∀ᶠ p : ℕ in atTop, (3 / ε : ℝ) < Real.log (p : ℝ) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_gt_atTop (3 / ε))
    have h_ev3 : ∀ᶠ p : ℕ in atTop, (10 / ε : ℝ) < Real.log (p : ℝ) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_gt_atTop (10 / ε))
    have h_ev4 : ∀ᶠ p : ℕ in atTop, (2 : ℝ) ≤ (p : ℝ) ^ ε :=
      ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (2 : ℝ))
    filter_upwards [eventually_ge_atTop 3, h_ev1, h_ev2, h_ev3, h_ev4]
      with p hp3 hrat hlog_gt1 hlog_gt2 hpe2 hp hp2
    by_contra hge
    push Not at hge
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨by omega⟩
    have hlogp : 1 < Real.log (p : ℝ) := one_lt_log_of_three_le hp3
    have hllp : 0 < Real.log (Real.log (p : ℝ)) := log_log_pos_of_three_le hp3
    let σ : ℝ := 1 + 3 / (ε * Real.log (p : ℝ))
    have hσ1 : 1 < σ := by
      dsimp only [σ]
      linarith [show (0 : ℝ) < 3 / (ε * Real.log (p : ℝ)) by positivity]
    have hσ_le2 : σ ≤ 2 := by
      dsimp only [σ]
      have : 3 / (ε * Real.log (p : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have := (div_lt_iff₀ hε).mp hlog_gt1
        linarith
      linarith
    have hσ_le_ll : σ ≤ 1 + 1 / Real.log (Real.log (p : ℝ)) := by
      dsimp only [σ]
      have hrat1 : Real.log (Real.log (p : ℝ)) / Real.log (p : ℝ) < ε / 3 :=
        lt_of_lt_of_le hrat (min_le_left _ _)
      have hmul : 3 * Real.log (Real.log (p : ℝ)) < ε * Real.log (p : ℝ) := by
        have h := (div_lt_iff₀ (by linarith)).mp hrat1
        linarith
      have hdiv : 3 / (ε * Real.log (p : ℝ)) ≤ 1 / Real.log (Real.log (p : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) hllp]
        linarith
      linarith
    let χ : DirichletCharacter ℂ p := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
    have hχ_ne : χ ≠ 1 := legendreDirichlet_ne_one hp2
    -- Upper bound from Littlewood
    have hupper : ‖χ.LFunction (σ : ℂ)‖ ≤ c₂ * Real.log (Real.log (p : ℝ)) :=
      (hLitt p hp3 χ hχ_ne σ hσ1.le (le_min hσ_le2 hσ_le_ll)).2
    -- Lower bound from real series comparison
    let M : ℕ := Nat.ceil ((p : ℝ) ^ ε)
    have hM_ge2 : 2 ≤ M := by
      exact_mod_cast le_trans hpe2 (Nat.le_ceil ((p : ℝ) ^ ε))
    have hM_ge1 : 1 ≤ M := by omega
    have hM_real : (p : ℝ) ^ ε ≤ (M : ℝ) := Nat.le_ceil _
    have hχ_one : ∀ n : ℕ, 1 ≤ n → n < M → (χ n).re = 1 := by
      intro n hn1 hnM
      have hn_lt_pe : (n : ℝ) < (p : ℝ) ^ ε := (Nat.lt_ceil).mp hnM
      have hn_lt_p : n < p := by
        have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
        have hpe_lt_p : (p : ℝ) ^ ε < (p : ℝ) := by
          simpa using Real.rpow_lt_rpow_of_exponent_lt hp1 hε1
        exact_mod_cast lt_trans hn_lt_pe hpe_lt_p
      have hn_lt_nr : n < Nat.leastNonresidue 2 p := by
        exact_mod_cast lt_of_lt_of_le hn_lt_pe hge
      have hq1 := quadraticChar_eq_one_of_lt_leastNonresidue (p := p) hn1 hn_lt_p hn_lt_nr
      change (((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) (n : ZMod p))).re = 1
      rw [MulChar.ringHomComp_apply, hq1]
      simp
    -- Expand `Re L(σ, χ)` as a real series
    have hLsum : LSeriesSummable (fun n ↦ χ n) (σ : ℂ) :=
      LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ χ.norm_le_one _) (by simpa using hσ1)
    have hre_L : (χ.LFunction (σ : ℂ)).re = ∑' k : ℕ, (χ (k + 1 : ℕ)).re * ((k + 1 : ℕ) : ℝ) ^ (-σ) := by
      rw [DirichletCharacter.LFunction_eq_LSeries χ (by simpa using hσ1), LSeries, Complex.re_tsum hLsum]
      have hre_sum : Summable (fun n ↦ (LSeries.term (fun m ↦ χ m) (σ : ℂ) n).re) :=
        Complex.reCLM.summable hLsum
      rw [← hre_sum.sum_add_tsum_nat_add 1]
      simp only [Finset.sum_range_one, LSeries.term_zero, zero_re, zero_add]
      congr 1 with k
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero k)]
      have hpow : ((k + 1 : ℕ) : ℂ) ^ (σ : ℂ) = ((((k + 1 : ℕ) : ℝ) ^ σ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg _)]
      rw [hpow, Complex.div_ofReal_re, Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]
    have hsum_full : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-σ)) := by
      simpa [Nat.add_comm] using (tsum_rpow_tail_le hσ1 (M := 1) le_rfl).1
    have hsum_χ : Summable (fun k : ℕ ↦ (χ (k + 1 : ℕ)).re * ((k + 1 : ℕ) : ℝ) ^ (-σ)) := by
      refine Summable.of_norm_bounded hsum_full fun k ↦ ?_
      have hpow_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpow_nn]
      have hre1 : |(χ (k + 1 : ℕ)).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
      calc |(χ (k + 1 : ℕ)).re| * ((k + 1 : ℕ) : ℝ) ^ (-σ)
          ≤ 1 * ((k + 1 : ℕ) : ℝ) ^ (-σ) := mul_le_mul_of_nonneg_right hre1 hpow_nn
        _ = ((k + 1 : ℕ) : ℝ) ^ (-σ) := one_mul _
    have hsum_diff : Summable (fun k : ℕ ↦ (1 - (χ (k + 1 : ℕ)).re) * ((k + 1 : ℕ) : ℝ) ^ (-σ)) := by
      have := hsum_full.sub hsum_χ
      exact this.congr fun k ↦ by ring
    have hdiff_split : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-σ)) -
        (∑' k : ℕ, (1 - (χ (k + 1 : ℕ)).re) * ((k + 1 : ℕ) : ℝ) ^ (-σ)) =
        (χ.LFunction (σ : ℂ)).re := by
      rw [hre_L, ← hsum_full.tsum_sub hsum_diff]
      congr 1 with k
      ring
    -- Bound the difference sum by `2 * ∑_{j ≥ 0} (M + j)^{-σ}`
    have hsum_tail_M := tsum_rpow_tail_le hσ1 hM_ge1
    have hdiff_le_tail : (∑' k : ℕ, (1 - (χ (k + 1 : ℕ)).re) * ((k + 1 : ℕ) : ℝ) ^ (-σ)) ≤
        2 * ∑' j : ℕ, ((M + j : ℕ) : ℝ) ^ (-σ) := by
      have hsplit := hsum_diff.sum_add_tsum_nat_add (M - 1)
      have hfin0 : ∑ k ∈ Finset.range (M - 1),
          (1 - (χ (k + 1 : ℕ)).re) * ((k + 1 : ℕ) : ℝ) ^ (-σ) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hklt : k + 1 < M := by
          have := Finset.mem_range.mp hk; omega
        rw [hχ_one (k + 1) (Nat.succ_pos k) hklt, sub_self, zero_mul]
      rw [hfin0, zero_add] at hsplit
      rw [← hsplit, ← tsum_mul_left]
      have hsum_shift : Summable (fun j : ℕ ↦
          (1 - (χ (j + (M - 1) + 1 : ℕ)).re) * ((j + (M - 1) + 1 : ℕ) : ℝ) ^ (-σ)) :=
        hsum_diff.comp_injective (add_left_injective (M - 1))
      refine hsum_shift.tsum_le_tsum (fun j ↦ ?_) (hsum_tail_M.1.mul_left 2)
      have hidx : j + (M - 1) + 1 = M + j := by omega
      rw [hidx]
      have hre1 : |(χ (M + j : ℕ)).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
      have hre_ge : -1 ≤ (χ (M + j : ℕ)).re := (abs_le.mp hre1).1
      have hpow_nn : 0 ≤ ((M + j : ℕ) : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      nlinarith
    -- Evaluate numeric bounds on the full sum and the tail
    have hfull_ge : (ε / 3) * Real.log (p : ℝ) ≤ ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-σ) := by
      have h1 := one_div_le_tsum_rpow hσ1
      have h2 : 1 / (σ - 1) = (ε / 3) * Real.log (p : ℝ) := by
        dsimp only [σ]; field_simp [hε.ne', (by linarith : Real.log (p : ℝ) ≠ 0)]; ring
      linarith
    have hM_pow : (M : ℝ) ^ (1 - σ) ≤ 1 / 20 := by
      have h1 : (M : ℝ) ^ (1 - σ) ≤ ((p : ℝ) ^ ε) ^ (1 - σ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hM_real (by linarith)
      have h2 : ((p : ℝ) ^ ε) ^ (1 - σ) = Real.exp (-3) := by
        have hp0 : (0 : ℝ) < p := by positivity
        rw [← Real.rpow_mul hp0.le, Real.rpow_def_of_pos hp0]
        congr 1
        dsimp only [σ]
        field_simp [hε.ne', (by linarith : Real.log (p : ℝ) ≠ 0)]
        ring
      have h3 : Real.exp (-3) ≤ 1 / 20 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 3) (by norm_num)]
        have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hsq : (2.718 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
        have he3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [he3]
        nlinarith
      linarith
    have hM_negσ : (M : ℝ) ^ (-σ) ≤ (M : ℝ) ^ (1 - σ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM_ge1) (by linarith)
    have htail_le : 2 * ∑' j : ℕ, ((M + j : ℕ) : ℝ) ^ (-σ) ≤
        (1 / 10 : ℝ) + (ε / 30) * Real.log (p : ℝ) := by
      have h1 := hsum_tail_M.2
      have h2 : 1 / (σ - 1) = (ε / 3) * Real.log (p : ℝ) := by
        dsimp only [σ]; field_simp [hε.ne', (by linarith : Real.log (p : ℝ) ≠ 0)]; ring
      have h3 : (M : ℝ) ^ (-σ) + (M : ℝ) ^ (1 - σ) / (σ - 1) =
          (M : ℝ) ^ (-σ) + (M : ℝ) ^ (1 - σ) * ((ε / 3) * Real.log (p : ℝ)) := by
        rw [div_eq_mul_inv, ← one_div, h2]
      have h4 : (M : ℝ) ^ (-σ) + (M : ℝ) ^ (1 - σ) * ((ε / 3) * Real.log (p : ℝ)) ≤
          (1 / 20) + (1 / 20) * ((ε / 3) * Real.log (p : ℝ)) := by
        have hpos : 0 ≤ (ε / 3) * Real.log (p : ℝ) := by positivity
        nlinarith
      nlinarith
    have hlower : (ε / 5) * Real.log (p : ℝ) ≤ ‖χ.LFunction (σ : ℂ)‖ := by
      have hre_ge : (ε / 5) * Real.log (p : ℝ) ≤ (χ.LFunction (σ : ℂ)).re := by
        have h10 : (1 / 10 : ℝ) < (ε / 10) * Real.log (p : ℝ) := by
          have := (div_lt_iff₀ hε).mp hlog_gt2
          linarith
        linarith
      exact hre_ge.trans (Complex.re_le_norm _)
    have hrat2 : Real.log (Real.log (p : ℝ)) / Real.log (p : ℝ) < ε / (10 * c₂) :=
      lt_of_lt_of_le hrat (min_le_right _ _)
    have hcontra : c₂ * Real.log (Real.log (p : ℝ)) < (ε / 10) * Real.log (p : ℝ) := by
      have h1 := (div_lt_iff₀ (by linarith : (0 : ℝ) < Real.log (p : ℝ))).mp hrat2
      have h2 : c₂ * (ε / (10 * c₂) * Real.log (p : ℝ)) = (ε / 10) * Real.log (p : ℝ) := by
        field_simp [hc₂_pos.ne']
      nlinarith
    nlinarith

end LeastQuadraticNonresidue
