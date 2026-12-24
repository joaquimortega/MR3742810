/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Potential.Lattice
import TauCeti.Algebra.Module.ZLattice.Summable

/-!
# Convergence of the sums in (1) and holomorphy in `s`

Section 1.1 of the paper of Marzo and Ortega-Cerdà on the expected Riesz energy of determinantal
processes on flat tori.

## Main results

* `summable_norm_nearTerm`, `summable_norm_farTerm`: the two sums in (1) converge absolutely.
* `differentiable_periodicRiesz`: for `x ∉ Λ`, `F_{s,Λ}(x)` is entire in `s`.
* `summable_norm_epsteinHurwitz`, `not_summable_norm_rpow`: the series `ζ_Λ(s; x)` converges
  absolutely for `Re s > d` and diverges for real `s ≤ d`.
* `cpow_neg_eq_nearTerm_add`: the splitting of `r^{-s}` at `t = 1`.

## Implementation notes

The analyticity in `s` of the two integrals of (1) is obtained from the differentiability of the
Mellin transform, so no derivative under the integral sign is needed. The divergence for `s ≤ d`
reduces to `s = d` and then to the non-integrability of `|y|^{-d}` at infinity, by tiling `ℝ^d`
with translates of a fundamental domain.
-/

public section

open MeasureTheory Metric Set Filter Module Topology
open scoped ENNReal Real

namespace PeriodicRiesz

variable {d : ℕ}

/-! ### Bounds for the two integrals of (1) -/

/-- `e^{-r² t} t^p` is integrable on `(1, ∞)` for `r ≠ 0` and every `p`. -/
theorem integrableOn_exp_neg_sq_mul_rpow_Ioi {r : ℝ} (hr : r ≠ 0) (p : ℝ) :
    IntegrableOn (fun t ↦ Real.exp (-(r ^ 2 * t)) * t ^ p) (Ioi 1) := by
  have hr2 : 0 < r ^ 2 / 2 := by positivity
  refine integrable_of_isBigO_exp_neg hr2 (ContinuousOn.mul (by fun_prop) ?_) ?_
  · exact continuousOn_id.rpow_const fun t ht ↦ Or.inl (by
      have : (1 : ℝ) ≤ t := ht
      simp only [id_eq]; positivity)
  · refine ((Asymptotics.isBigO_refl (fun t ↦ Real.exp (-(r ^ 2 * t))) atTop).mul
      (isLittleO_rpow_exp_pos_mul_atTop p hr2).isBigO).congr_right fun t ↦ ?_
    rw [← Real.exp_add]
    congr 1
    ring

/-- `(π/t)^{d/2} e^{-a/t} t^p` is bounded on `(0, 1]`, for every `p`. -/
private lemma exists_farIntegrand_le (d : ℕ) {r : ℝ} (hr : r ≠ 0) (p : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
      (π / t) ^ ((d : ℝ) / 2) * Real.exp (-(π ^ 2 * r ^ 2 / t)) * t ^ p ≤ C := by
  have ha : 0 < π ^ 2 * r ^ 2 := by positivity
  set a := π ^ 2 * r ^ 2
  set n := ⌈(d : ℝ) / 2 - p⌉₊
  refine ⟨π ^ ((d : ℝ) / 2) * (n.factorial / a ^ n), by positivity, fun t ht ↦ ?_⟩
  have ht0 : 0 < t := ht.1
  have hu : 1 ≤ t⁻¹ := (one_le_inv₀ ht0).2 ht.2
  have h1 : (π / t) ^ ((d : ℝ) / 2) * t ^ p = π ^ ((d : ℝ) / 2) * t⁻¹ ^ ((d : ℝ) / 2 - p) := by
    rw [div_eq_mul_inv, Real.mul_rpow Real.pi_pos.le (by positivity),
      Real.rpow_sub (by positivity), Real.inv_rpow ht0.le p, div_inv_eq_mul, mul_assoc]
  have h2 : t⁻¹ ^ ((d : ℝ) / 2 - p) ≤ t⁻¹ ^ n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hu (Nat.le_ceil _)
  have h3 : t⁻¹ ^ n * Real.exp (-(a / t)) ≤ n.factorial / a ^ n := by
    have h := Real.pow_div_factorial_le_exp (a * t⁻¹) (by positivity) n
    rw [div_le_iff₀ (by positivity), mul_pow] at h
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity),
      div_eq_mul_inv a, mul_comm (t⁻¹ ^ n), mul_comm (n.factorial : ℝ)]
    exact h
  calc (π / t) ^ ((d : ℝ) / 2) * Real.exp (-(a / t)) * t ^ p
      = π ^ ((d : ℝ) / 2) * (t⁻¹ ^ ((d : ℝ) / 2 - p) * Real.exp (-(a / t))) := by
        rw [mul_right_comm, h1, mul_assoc]
    _ ≤ π ^ ((d : ℝ) / 2) * (n.factorial / a ^ n) := by
        gcongr
        exact (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans h3

/-- `(π/t)^{d/2} e^{-π² r²/t} t^p` is integrable on `(0, 1]` for `r ≠ 0` and every `p`. -/
theorem integrableOn_farIntegrand (d : ℕ) {r : ℝ} (hr : r ≠ 0) (p : ℝ) :
    IntegrableOn (fun t ↦ (π / t) ^ ((d : ℝ) / 2) * Real.exp (-(π ^ 2 * r ^ 2 / t)) * t ^ p)
      (Ioc 0 1) := by
  obtain ⟨C, _, hC⟩ := exists_farIntegrand_le d hr p
  refine IntegrableOn.of_bound measure_Ioc_lt_top (by fun_prop) C ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht ↦ ?_)
  have ht0 : 0 < t := ht.1
  rw [Real.norm_of_nonneg (by positivity)]
  exact hC t ht

/-- The norm of an integrand of (1): `‖a t^{s/2-1} / Γ(s/2)‖ = |Γ(s/2)|⁻¹ a t^{Re s/2-1}` for
`a ≥ 0` and `t > 0`. -/
theorem norm_ofReal_mul_cpow_div_Gamma {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) (s : ℂ) :
    ‖(a : ℂ) * ((t : ℂ) ^ (s / 2 - 1) / Complex.Gamma (s / 2))‖ =
      ‖(Complex.Gamma (s / 2))⁻¹‖ * (a * t ^ (s.re / 2 - 1)) := by
  rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real,
    Real.norm_of_nonneg ha, norm_inv]
  simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]
  ring

/-- `‖nearTerm s r‖` is at most `|Γ(s/2)|⁻¹` times the integral of the norm of the integrand. -/
theorem norm_nearTerm_le (s : ℂ) (r : ℝ) :
    ‖nearTerm s r‖ ≤ ‖(Complex.Gamma (s / 2))⁻¹‖ *
      ∫ t in Ioi (1 : ℝ), Real.exp (-(r ^ 2 * t)) * t ^ (s.re / 2 - 1) := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  exact norm_ofReal_mul_cpow_div_Gamma (Real.exp_pos _).le (zero_lt_one.trans ht) s

/-- `‖farTerm d s r‖` is at most `|Γ(s/2)|⁻¹` times the integral of the norm of the integrand. -/
theorem norm_farTerm_le (d : ℕ) (s : ℂ) (r : ℝ) :
    ‖farTerm d s r‖ ≤ ‖(Complex.Gamma (s / 2))⁻¹‖ *
      ∫ t in Ioc (0 : ℝ) 1, (π / t) ^ ((d : ℝ) / 2) * Real.exp (-(π ^ 2 * r ^ 2 / t)) *
        t ^ (s.re / 2 - 1) := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  have ht0 : 0 < t := ht.1
  exact norm_ofReal_mul_cpow_div_Gamma (by positivity) ht0 s

/-- If `∑_i e^{-r_i²/2}` converges, then `r_i² ≥ 1` except for finitely many `i`. -/
theorem eventually_one_le_sq_of_summable_exp {ι : Type*} {r : ι → ℝ}
    (h : Summable fun i ↦ Real.exp (-(r i ^ 2) / 2)) : ∀ᶠ i in cofinite, 1 ≤ r i ^ 2 := by
  filter_upwards [h.tendsto_cofinite_zero.eventually_lt_const (Real.exp_pos (-1 / 2))] with i hi
  rw [Real.exp_lt_exp] at hi
  linarith

/-- The integrals `∫_1^∞ e^{-r_i² t} t^p dt` are summable if `∑_i e^{-r_i²/2}` converges. -/
theorem summable_integral_exp_neg_sq_mul_rpow_Ioi {ι : Type*} {r : ι → ℝ}
    (h : Summable fun i ↦ Real.exp (-(r i ^ 2) / 2)) (p : ℝ) :
    Summable fun i ↦ ∫ t in Ioi (1 : ℝ), Real.exp (-(r i ^ 2 * t)) * t ^ p := by
  have h2 : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have h0 : Real.sqrt (1 / 2) ≠ 0 := by positivity
  refine Summable.of_norm_bounded_eventually
    (h.mul_right (∫ t in Ioi (1 : ℝ), Real.exp (-(Real.sqrt (1 / 2) ^ 2 * t)) * t ^ p)) ?_
  filter_upwards [eventually_one_le_sq_of_summable_exp h] with i hi
  have hri : r i ≠ 0 := by
    intro h0'
    rw [h0'] at hi
    norm_num at hi
  have hnonneg : ∀ t ∈ Ioi (1 : ℝ), 0 ≤ Real.exp (-(r i ^ 2 * t)) * t ^ p := fun t ht ↦ by
    have : (0 : ℝ) < t := zero_lt_one.trans ht
    positivity
  rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi hnonneg), ← integral_const_mul]
  refine setIntegral_mono_on (integrableOn_exp_neg_sq_mul_rpow_Ioi hri p)
    ((integrableOn_exp_neg_sq_mul_rpow_Ioi h0 p).const_mul _) measurableSet_Ioi fun t ht ↦ ?_
  have ht1 : (1 : ℝ) < t := ht
  have : (0 : ℝ) < t := zero_lt_one.trans ht1
  rw [← mul_assoc, ← Real.exp_add, h2]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
  nlinarith [mul_nonneg (sub_nonneg.2 hi) (sub_nonneg.2 ht1.le)]

/-- The integrals `∫_0^1 (π/t)^{d/2} e^{-π² r_i²/t} t^p dt` are summable if `∑_i e^{-r_i²/2}`
converges. -/
theorem summable_integral_farIntegrand (d : ℕ) {ι : Type*} {r : ι → ℝ}
    (h : Summable fun i ↦ Real.exp (-(r i ^ 2) / 2)) (p : ℝ) :
    Summable fun i ↦ ∫ t in Ioc (0 : ℝ) 1,
      (π / t) ^ ((d : ℝ) / 2) * Real.exp (-(π ^ 2 * r i ^ 2 / t)) * t ^ p := by
  have h2 : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have h0 : Real.sqrt (1 / 2) ≠ 0 := by positivity
  refine Summable.of_norm_bounded_eventually (h.mul_right (∫ t in Ioc (0 : ℝ) 1,
    (π / t) ^ ((d : ℝ) / 2) * Real.exp (-(π ^ 2 * Real.sqrt (1 / 2) ^ 2 / t)) * t ^ p)) ?_
  filter_upwards [eventually_one_le_sq_of_summable_exp h] with i hi
  have hri : r i ≠ 0 := by
    intro h0'
    rw [h0'] at hi
    norm_num at hi
  have hnonneg : ∀ t ∈ Ioc (0 : ℝ) 1,
      0 ≤ (π / t) ^ ((d : ℝ) / 2) * Real.exp (-(π ^ 2 * r i ^ 2 / t)) * t ^ p := fun t ht ↦ by
    have : (0 : ℝ) < t := ht.1
    positivity
  rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioc hnonneg), ← integral_const_mul]
  refine setIntegral_mono_on (integrableOn_farIntegrand d hri p)
    ((integrableOn_farIntegrand d h0 p).const_mul _) measurableSet_Ioc fun t ht ↦ ?_
  have ht0 : (0 : ℝ) < t := ht.1
  have key : Real.exp (-(π ^ 2 * r i ^ 2 / t)) ≤
      Real.exp (-(r i ^ 2) / 2) * Real.exp (-(π ^ 2 * Real.sqrt (1 / 2) ^ 2 / t)) := by
    rw [← Real.exp_add, Real.exp_le_exp, h2]
    have hu : 1 ≤ t⁻¹ := (one_le_inv₀ ht0).2 ht.2
    have hπ : 1 ≤ π ^ 2 := one_le_pow₀ (by linarith [Real.pi_gt_three])
    have h1 : r i ^ 2 / 2 + t⁻¹ / 2 ≤ r i ^ 2 * t⁻¹ := by
      nlinarith [mul_nonneg (sub_nonneg.2 hi) (sub_nonneg.2 hu)]
    have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg π)
    have h4 := mul_le_mul_of_nonneg_right hπ (show 0 ≤ r i ^ 2 / 2 by positivity)
    simp only [div_eq_mul_inv] at h3 h4 ⊢
    linarith
  calc (π / t) ^ ((d : ℝ) / 2) * Real.exp (-(π ^ 2 * r i ^ 2 / t)) * t ^ p
      ≤ (π / t) ^ ((d : ℝ) / 2) * (Real.exp (-(r i ^ 2) / 2) *
          Real.exp (-(π ^ 2 * Real.sqrt (1 / 2) ^ 2 / t))) * t ^ p := by gcongr
    _ = _ := by ring

/-! ### Sums of the two integrals of (1): convergence and analyticity in `s` -/

/-- The sum `∑_i nearTerm s r_i` converges absolutely if `∑_i e^{-r_i²/2}` converges. -/
theorem summable_norm_nearTerm_of_summable {ι : Type*} {r : ι → ℝ}
    (h : Summable fun i ↦ Real.exp (-(r i ^ 2) / 2)) (s : ℂ) :
    Summable fun i ↦ ‖nearTerm s (r i)‖ :=
  ((summable_integral_exp_neg_sq_mul_rpow_Ioi h (s.re / 2 - 1)).mul_left _).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _)    fun i ↦ norm_nearTerm_le s (r i)

/-- The sum `∑_i farTerm d s r_i` converges absolutely if `∑_i e^{-r_i²/2}` converges. -/
theorem summable_norm_farTerm_of_summable (d : ℕ) {ι : Type*} {r : ι → ℝ}
    (h : Summable fun i ↦ Real.exp (-(r i ^ 2) / 2)) (s : ℂ) :
    Summable fun i ↦ ‖farTerm d s (r i)‖ :=
  ((summable_integral_farIntegrand d h (s.re / 2 - 1)).mul_left _).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _)    fun i ↦ norm_farTerm_le d s (r i)

/-- `s ↦ 1 / Γ(s/2)` is entire. -/
theorem differentiable_one_div_Gamma_half :
    Differentiable ℂ fun s : ℂ ↦ (Complex.Gamma (s / 2))⁻¹ :=
  Complex.differentiable_one_div_Gamma.comp (differentiable_id.div_const 2)

private lemma differentiable_nearTerm {r : ℝ} (hr : r ≠ 0) :
    Differentiable ℂ fun s ↦ nearTerm s r := by
  set f : ℝ → ℂ := (Ioi (1 : ℝ)).indicator fun t ↦ (Real.exp (-(r ^ 2 * t)) : ℂ) with hf
  have heq : (fun s ↦ nearTerm s r) =
      fun s ↦ (Complex.Gamma (s / 2))⁻¹ * mellin f (s / 2) := by
    funext s
    have h1 : mellin f (s / 2) = ∫ t in Ioi (1 : ℝ),
        (t : ℂ) ^ (s / 2 - 1) * (Real.exp (-(r ^ 2 * t)) : ℂ) := by
      have h2 : (fun t : ℝ ↦ (t : ℂ) ^ (s / 2 - 1) • f t) = (Ioi (1 : ℝ)).indicator
          fun t ↦ (t : ℂ) ^ (s / 2 - 1) * (Real.exp (-(r ^ 2 * t)) : ℂ) := by
        funext t
        by_cases ht : t ∈ Ioi (1 : ℝ) <;> simp [hf, ht]
      rw [mellin, h2, setIntegral_indicator measurableSet_Ioi,
        inter_eq_right.2 (Ioi_subset_Ioi zero_le_one)]
    rw [h1, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
  rw [heq]
  intro s
  refine (differentiable_one_div_Gamma_half s).mul ?_
  suffices h : DifferentiableAt ℂ (mellin f) (s / 2) from
    DifferentiableAt.comp (g := mellin f) (f := fun y : ℂ ↦ y / 2) s h
      (differentiableAt_id.div_const (2 : ℂ))
  have hloc : LocallyIntegrable f := by
    refine LocallyIntegrable.indicator ?_ measurableSet_Ioi
    exact Continuous.locallyIntegrable (by fun_prop)
  refine mellin_differentiableAt_of_isBigO_rpow (a := (s / 2).re + 1) (b := (s / 2).re - 1)
    (hloc.locallyIntegrableOn _) ?_ (lt_add_one _) ?_ (sub_one_lt _)
  · have h1 : (fun t ↦ Real.exp (-(r ^ 2) * t)) =O[atTop]
        fun t ↦ t ^ (-((s / 2).re + 1)) :=
      (isLittleO_exp_neg_mul_rpow_atTop (by positivity) _).isBigO
    refine (Complex.isBigO_ofReal_left.2 h1).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    simp [hf, ht, neg_mul]
  · refine (Asymptotics.isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    simp [hf, not_lt.2 ht.2.le]

private lemma differentiable_farTerm (d : ℕ) {r : ℝ} (hr : r ≠ 0) :
    Differentiable ℂ fun s ↦ farTerm d s r := by
  set g : ℝ → ℂ := (Ioc (0 : ℝ) 1).indicator fun t ↦
    (((π / t) ^ ((d : ℝ) / 2) * Real.exp (-(π ^ 2 * r ^ 2 / t)) : ℝ) : ℂ) with hg
  have heq : (fun s ↦ farTerm d s r) =
      fun s ↦ (Complex.Gamma (s / 2))⁻¹ * mellin g (s / 2) := by
    funext s
    have h1 : mellin g (s / 2) = ∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ (s / 2 - 1) *
        (((π / t) ^ ((d : ℝ) / 2) * Real.exp (-(π ^ 2 * r ^ 2 / t)) : ℝ) : ℂ) := by
      have h2 : (fun t : ℝ ↦ (t : ℂ) ^ (s / 2 - 1) • g t) = (Ioc (0 : ℝ) 1).indicator
          fun t ↦ (t : ℂ) ^ (s / 2 - 1) *
            (((π / t) ^ ((d : ℝ) / 2) * Real.exp (-(π ^ 2 * r ^ 2 / t)) : ℝ) : ℂ) := by
        funext t
        by_cases ht : t ∈ Ioc (0 : ℝ) 1
        · simp only [hg, indicator_of_mem ht, smul_eq_mul]
        · simp only [hg, indicator_of_notMem ht, smul_zero]
      rw [mellin, h2, setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.2 Ioc_subset_Ioi_self]
    rw [h1, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by ring
  rw [heq]
  intro s
  refine (differentiable_one_div_Gamma_half s).mul ?_
  suffices h : DifferentiableAt ℂ (mellin g) (s / 2) from
    DifferentiableAt.comp (g := mellin g) (f := fun y : ℂ ↦ y / 2) s h
      (differentiableAt_id.div_const (2 : ℂ))
  have hbound : ∀ p : ℝ, ∃ C, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ‖g t‖ * t ^ p ≤ C := by
    intro p
    obtain ⟨C, hC0, hC⟩ := exists_farIntegrand_le d hr p
    refine ⟨C, hC0, fun t ht ↦ ?_⟩
    have ht0 : (0 : ℝ) < t := ht.1
    rw [hg, indicator_of_mem ht, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact hC t ht
  have hloc : LocallyIntegrable g := by
    obtain ⟨C, hC0, hC⟩ := hbound 0
    have hm : Measurable g := by
      refine Measurable.indicator ?_ measurableSet_Ioc
      fun_prop
    refine (locallyIntegrable_const C).mono hm.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg hC0]
    by_cases ht : t ∈ Ioc (0 : ℝ) 1
    · simpa using hC t ht
    · simpa [hg, indicator_of_notMem ht] using hC0
  refine mellin_differentiableAt_of_isBigO_rpow (a := (s / 2).re + 1) (b := (s / 2).re - 1)
    (hloc.locallyIntegrableOn _) ?_ (lt_add_one _) ?_ (sub_one_lt _)
  · refine (Asymptotics.isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    simp [hg, not_le.2 ht]
  · obtain ⟨C, _, hC⟩ := hbound ((s / 2).re - 1)
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have ht0 : (0 : ℝ) < t := ht.1
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg ht0.le, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    exact hC t ⟨ht0, ht.2.le⟩

private lemma exists_norm_one_div_Gamma_le (R : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ s ∈ ball (0 : ℂ) R, ‖(Complex.Gamma (s / 2))⁻¹‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    differentiable_one_div_Gamma_half.continuous.continuousOn
  exact ⟨max M 0, le_max_right _ _,
    fun s hs ↦ (hM s (ball_subset_closedBall hs)).trans (le_max_left _ _)⟩

/-- `s ↦ ∑_i nearTerm s r_i` is entire if `r_i ≠ 0` and `∑_i e^{-r_i²/2}` converges. -/
theorem differentiable_tsum_nearTerm {ι : Type*} {r : ι → ℝ} (hr : ∀ i, r i ≠ 0)
    (h : Summable fun i ↦ Real.exp (-(r i ^ 2) / 2)) :
    Differentiable ℂ fun s ↦ ∑' i, nearTerm s (r i) := by
  intro s
  obtain ⟨M, hM0, hM⟩ := exists_norm_one_div_Gamma_le (‖s‖ + 1)
  have hs : s ∈ ball (0 : ℂ) (‖s‖ + 1) := by simp
  refine (Complex.differentiableOn_tsum_of_summable_norm
    ((summable_integral_exp_neg_sq_mul_rpow_Ioi h ((‖s‖ + 1) / 2)).mul_left M)
    (fun i ↦ (differentiable_nearTerm (hr i)).differentiableOn) isOpen_ball
    fun i z hz ↦ ?_).differentiableAt (isOpen_ball.mem_nhds hs)
  have hz' : z.re ≤ ‖s‖ + 1 :=
    (Complex.re_le_norm z).trans (mem_ball_zero_iff.1 hz).le
  have hpos : ∀ t ∈ Ioi (1 : ℝ), (0 : ℝ) < t := fun t ht ↦ zero_lt_one.trans ht
  refine (norm_nearTerm_le z (r i)).trans (mul_le_mul (hM z hz) ?_ ?_ hM0)
  · refine setIntegral_mono_on (integrableOn_exp_neg_sq_mul_rpow_Ioi (hr i) _)
      (integrableOn_exp_neg_sq_mul_rpow_Ioi (hr i) _) measurableSet_Ioi fun t ht ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    exact Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) (by linarith [norm_nonneg s])
  · refine setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
    have := hpos t ht
    positivity

/-- `s ↦ ∑_i c_i farTerm d s r_i` is entire if `|c_i| ≤ 1`, `r_i ≠ 0` and `∑_i e^{-r_i²/2}`
converges. -/
theorem differentiable_tsum_mul_farTerm (d : ℕ) {ι : Type*} {r : ι → ℝ} {c : ι → ℂ}
    (hc : ∀ i, ‖c i‖ ≤ 1) (hr : ∀ i, r i ≠ 0)
    (h : Summable fun i ↦ Real.exp (-(r i ^ 2) / 2)) :
    Differentiable ℂ fun s ↦ ∑' i, c i * farTerm d s (r i) := by
  intro s
  obtain ⟨M, hM0, hM⟩ := exists_norm_one_div_Gamma_le (‖s‖ + 1)
  have hs : s ∈ ball (0 : ℂ) (‖s‖ + 1) := by simp
  refine (Complex.differentiableOn_tsum_of_summable_norm
    ((summable_integral_farIntegrand d h (-((‖s‖ + 1) / 2) - 1)).mul_left M)
    (fun i ↦ ((differentiable_farTerm d (hr i)).const_mul (c i)).differentiableOn) isOpen_ball
    fun i z hz ↦ ?_).differentiableAt (isOpen_ball.mem_nhds hs)
  have hz' : -(‖s‖ + 1) ≤ z.re := by
    have h1 := (abs_le.1 (Complex.abs_re_le_norm z)).1
    have h2 := mem_ball_zero_iff.1 hz
    linarith
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hc i)).trans ?_
  refine (norm_farTerm_le d z (r i)).trans (mul_le_mul (hM z hz) ?_ ?_ hM0)
  · refine setIntegral_mono_on (integrableOn_farIntegrand d (hr i) _)
      (integrableOn_farIntegrand d (hr i) _) measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : (0 : ℝ) < t := ht.1
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_ge ht0 ht.2 (by linarith)
  · refine setIntegral_nonneg measurableSet_Ioc fun t ht ↦ ?_
    have : (0 : ℝ) < t := ht.1
    positivity

/-! ### The splitting of `r^{-s}` at `t = 1` -/

private lemma integrableOn_Ioc_exp_mul_rpow (a : ℝ) {p : ℝ} (hp : -1 < p) (ha : 0 ≤ a) :
    IntegrableOn (fun t ↦ Real.exp (-(a * t)) * t ^ p) (Ioc 0 1) := by
  have h : IntegrableOn (fun t : ℝ ↦ t ^ p) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' hp)
  refine Integrable.mono' h (by fun_prop) ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht ↦ ?_)
  have ht0 : (0 : ℝ) < t := ht.1
  rw [Real.norm_of_nonneg (by positivity)]
  refine mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.2 ?_)
  have := mul_nonneg ha ht0.le
  linarith

/-- `e^{-a t} t^{s/2-1} / Γ(s/2)` is integrable on `(0, 1]` for `a ≥ 0` and `Re s > 0`. -/
theorem integrableOn_exp_mul_cpow_div_Gamma_Ioc {a : ℝ} (ha : 0 ≤ a) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (Real.exp (-(a * t)) : ℂ) *
      ((t : ℂ) ^ (s / 2 - 1) / Complex.Gamma (s / 2))) (Ioc 0 1) := by
  refine Integrable.mono'
    ((integrableOn_Ioc_exp_mul_rpow a (p := s.re / 2 - 1) (by linarith) ha).const_mul
      ‖(Complex.Gamma (s / 2))⁻¹‖) ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    fun_prop
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht ↦ ?_)
    exact (norm_ofReal_mul_cpow_div_Gamma (Real.exp_pos _).le ht.1 s).le

/-- `∫_0^1 t^z dt = 1 / (z + 1)` for `Re z > -1`. -/
theorem integral_cpow_Ioc_zero_one {z : ℂ} (hz : -1 < z.re) :
    ∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ z = (z + 1)⁻¹ := by
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_cpow (Or.inl hz)]
  have h : z + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  simp [Complex.zero_cpow h]

/-- `∫_0^1 t^{s/2-1} dt / Γ(s/2) = 1 / Γ(s/2 + 1)` for `Re s > 0`: the value at `r = 0` of the
integral over `(0, 1]` of the Gaussian. -/
theorem integral_Ioc_cpow_div_Gamma {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ (s / 2 - 1) / Complex.Gamma (s / 2) =
      (Complex.Gamma (s / 2 + 1))⁻¹ := by
  have hs0 : s / 2 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.div_ofNat_re, Complex.zero_re] at this
    linarith
  have h1 : -1 < (s / 2 - 1).re := by
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]
    linarith
  rw [integral_div, integral_cpow_Ioc_zero_one h1, sub_add_cancel, Complex.Gamma_add_one _ hs0,
    mul_inv, div_eq_mul_inv]

/-- `r^{-s}` is `nearTerm s r` plus the same integral over `(0, 1]`, for `r > 0` and
`Re s > 0`. -/
theorem cpow_neg_eq_nearTerm_add {r : ℝ} (hr : 0 < r) {s : ℂ} (hs : 0 < s.re) :
    (r : ℂ) ^ (-s) = nearTerm s r + ∫ t in Ioc (0 : ℝ) 1, (Real.exp (-(r ^ 2 * t)) : ℂ) *
      ((t : ℂ) ^ (s / 2 - 1) / Complex.Gamma (s / 2)) := by
  have hs2 : 0 < (s / 2).re := by
    rw [Complex.div_ofNat_re]
    linarith
  have hG : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs2
  have hr2 : 0 < r ^ 2 := by positivity
  have hpow : (1 / ((r ^ 2 : ℝ) : ℂ)) ^ (s / 2) = (r : ℂ) ^ (-s) := by
    have h1 : (1 / ((r ^ 2 : ℝ) : ℂ)) = (((r ^ 2)⁻¹ : ℝ) : ℂ) := by
      rw [one_div, Complex.ofReal_inv]
    rw [h1, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hr.ne'),
      ← Complex.ofReal_log (by positivity), ← Complex.ofReal_log hr.le, Real.log_inv,
      Real.log_pow]
    congr 1
    push_cast
    ring
  have hfull : ∫ t in Ioi (0 : ℝ), (Real.exp (-(r ^ 2 * t)) : ℂ) *
      ((t : ℂ) ^ (s / 2 - 1) / Complex.Gamma (s / 2)) = (r : ℂ) ^ (-s) := by
    have h1 : ∫ t in Ioi (0 : ℝ), (Real.exp (-(r ^ 2 * t)) : ℂ) *
        ((t : ℂ) ^ (s / 2 - 1) / Complex.Gamma (s / 2)) =
        (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s / 2 - 1) *
          Complex.exp (-(((r ^ 2 : ℝ) : ℂ) * t))) / Complex.Gamma (s / 2) := by
      rw [← integral_div]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp only [Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul]
      ring
    rw [h1, Complex.integral_cpow_mul_exp_neg_mul_Ioi hs2 hr2, mul_div_cancel_right₀ _ hG, hpow]
  have hnear : IntegrableOn (fun t : ℝ ↦ (Real.exp (-(r ^ 2 * t)) : ℂ) *
      ((t : ℂ) ^ (s / 2 - 1) / Complex.Gamma (s / 2))) (Ioi 1) := by
    refine Integrable.mono' ((integrableOn_exp_neg_sq_mul_rpow_Ioi hr.ne' (s.re / 2 - 1)).const_mul
      ‖(Complex.Gamma (s / 2))⁻¹‖) (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_)
    exact (norm_ofReal_mul_cpow_div_Gamma (Real.exp_pos _).le (zero_lt_one.trans ht) s).le
  rw [← hfull, ← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (integrableOn_exp_mul_cpow_div_Gamma_Ioc hr2.le hs) hnear, add_comm]
  rfl

/-! ### Sums over a lattice -/

omit d in
/-- A sum is the term at `b` plus the sum over the other indices. -/
theorem tsum_eq_apply_add_tsum_ne {β α : Type*} [AddCommGroup α] [UniformSpace α]
    [IsUniformAddGroup α] [CompleteSpace α] [T2Space α] {f : β → α} (hf : Summable f) (b : β) :
    ∑' x, f x = f b + ∑' x : {x // x ≠ b}, f x := by
  rw [← hf.tsum_subtype_add_tsum_subtype_compl {b}, tsum_singleton b f]
  rfl

/-- The norm of a nonzero vector of a subgroup is not `0`. -/
theorem norm_coe_ne_zero {L : Submodule ℤ (Euc d)} (v : {v : L // v ≠ 0}) :
    ‖((v : L) : Euc d)‖ ≠ 0 := by
  rw [Ne, norm_eq_zero, ZeroMemClass.coe_eq_zero]
  exact v.property

/-- `x + v ≠ 0` if `x ∉ Λ` and `v ∈ Λ`. -/
theorem norm_add_coe_ne_zero {Λ : Submodule ℤ (Euc d)} {x : Euc d} (hx : x ∉ Λ) (v : Λ) :
    ‖x + v‖ ≠ 0 := by
  rw [Ne, norm_eq_zero, add_eq_zero_iff_eq_neg]
  intro h
  exact hx (h ▸ neg_mem v.property)

variable (Λ : Submodule ℤ (Euc d)) [DiscreteTopology Λ]

/-- `∑_{v ∈ Λ} e^{-|x+v|²/2}` converges. -/
theorem summable_exp_neg_norm_add_sq_half (x : Euc d) :
    Summable fun v : Λ ↦ Real.exp (-(‖x + v‖ ^ 2) / 2) := by
  refine (ZLattice.summable_exp_neg_mul_norm_add_sq Λ (c := 1 / 2) (by norm_num) x).congr
    fun v ↦ ?_
  congr 1
  ring

/-- `∑_{v ∈ Λ \ {0}} e^{-|v|²/2}` converges. -/
theorem summable_exp_neg_norm_sq_half_ne_zero :
    Summable fun v : {v : Λ // v ≠ 0} ↦ Real.exp (-(‖(v : Euc d)‖ ^ 2) / 2) := by
  have h := (summable_exp_neg_norm_add_sq_half Λ 0).comp_injective
    (Subtype.val_injective (p := fun v : Λ ↦ v ≠ 0))
  simpa only [Function.comp_def, zero_add] using h

/-! ### Real values of the two integrals of (1) -/

/-- For real `s` the factor `t^{s/2-1} / Γ(s/2)` of the integrals in (1) is real. -/
theorem cpow_div_Gamma_half_ofReal (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (t : ℂ) ^ ((s : ℂ) / 2 - 1) / Complex.Gamma ((s : ℂ) / 2) =
      ((t ^ (s / 2 - 1) / Real.Gamma (s / 2) : ℝ) : ℂ) := by
  rw [Complex.ofReal_div, Complex.ofReal_cpow ht, ← Complex.Gamma_ofReal]
  push_cast
  rfl

/-- `nearTerm s r` for real `s` as a real integral. -/
theorem nearTerm_ofReal (s r : ℝ) :
    nearTerm s r = ((∫ t in Ioi (1 : ℝ), Real.exp (-(r ^ 2 * t)) *
      (t ^ (s / 2 - 1) / Real.Gamma (s / 2)) : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
  rw [cpow_div_Gamma_half_ofReal s ht0.le, ← Complex.ofReal_mul]

/-- `farTerm d s r` for real `s` as a real integral. -/
theorem farTerm_ofReal (d : ℕ) (s r : ℝ) :
    farTerm d s r = ((∫ t in Ioc (0 : ℝ) 1,
      (π / t) ^ ((d : ℝ) / 2) * Real.exp (-(π ^ 2 * r ^ 2 / t)) *
        (t ^ (s / 2 - 1) / Real.Gamma (s / 2)) : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  rw [cpow_div_Gamma_half_ofReal s ht.1.le, ← Complex.ofReal_mul]

/-- For real `s` the values of `nearTerm` are real. -/
theorem nearTerm_im (s r : ℝ) : (nearTerm s r).im = 0 := by
  rw [nearTerm_ofReal, Complex.ofReal_im]

/-- For real `s` the values of `farTerm` are real. -/
theorem farTerm_im (d : ℕ) (s r : ℝ) : (farTerm d s r).im = 0 := by
  rw [farTerm_ofReal, Complex.ofReal_im]

/-! ### The second sum of (1) -/

variable [IsZLattice ℝ Λ]

/-- The second sum of (1), with the characters, converges absolutely. -/
theorem summable_norm_exp_mul_farTerm (s : ℂ) (x : Euc d) :
    Summable fun w : {w : dualLattice Λ // w ≠ 0} ↦
      ‖Complex.exp (2 * π * Complex.I * (inner ℝ x (w : Euc d) : ℝ)) *
        farTerm d s ‖(w : Euc d)‖‖ := by
  refine (summable_norm_farTerm_of_summable d
    (summable_exp_neg_norm_sq_half_ne_zero (dualLattice Λ)) s).congr fun w ↦ ?_
  rw [norm_mul, norm_exp_two_pi_I_mul, one_mul]

/-- The second sum of (1) is a continuous function of `x`. -/
theorem continuous_tsum_exp_mul_farTerm (s : ℂ) :
    Continuous fun x : Euc d ↦ ∑' w : {w : dualLattice Λ // w ≠ 0},
      Complex.exp (2 * π * Complex.I * (inner ℝ x (w : Euc d) : ℝ)) *
        farTerm d s ‖(w : Euc d)‖ := by
  refine continuous_tsum (fun w ↦ by fun_prop)
    (summable_norm_farTerm_of_summable d
      (summable_exp_neg_norm_sq_half_ne_zero (dualLattice Λ)) s) fun w x ↦ ?_
  rw [norm_mul, norm_exp_two_pi_I_mul, one_mul]

/-! ### The sums of (1) and the Epstein–Hurwitz zeta function -/

/-- For `Re s > d` the series `ζ_Λ(s; x) = ∑_v |x + v|^{-s}` converges absolutely. -/
theorem summable_norm_epsteinHurwitz {s : ℂ} (hs : (d : ℝ) < s.re) (x : Euc d) :
    Summable fun v : Λ ↦ ‖((‖x + v‖ : ℝ) : ℂ) ^ (-s)‖ := by
  have hσ : 0 < s.re := (Nat.cast_nonneg d).trans_lt hs
  have hrank : Module.finrank ℤ Λ = d := by
    rw [ZLattice.rank ℝ Λ, finrank_euclideanSpace_fin]
  refine (ZLattice.summable_norm_sub_rpow Λ (-s.re) (by rw [hrank]; linarith) (-x)).congr
    fun v ↦ ?_
  rw [Complex.norm_cpow_eq_rpow_re_of_nonneg (norm_nonneg _) (by simpa using hσ.ne'),
    Complex.neg_re, sub_neg_eq_add, add_comm]

/-- For `s ≤ d` the series `∑_v |x + v|^{-s}` diverges for all `x`. -/
theorem not_summable_norm_rpow (hd : 0 < d) {s : ℝ} (hs : s ≤ d) (x : Euc d) :
    ¬ Summable fun v : Λ ↦ ‖x + v‖ ^ (-s) := by
  intro h
  have : NeZero d := ⟨hd.ne'⟩
  -- the series with the exponent `d` converges too
  have h' : Summable fun v : Λ ↦ ‖x + v‖ ^ (-(d : ℝ)) := by
    refine Summable.of_norm_bounded_eventually h ?_
    filter_upwards
      [eventually_one_le_sq_of_summable_exp (summable_exp_neg_norm_add_sq_half Λ x)] with v hv
    have h1 : 1 ≤ ‖x + v‖ := by nlinarith [norm_nonneg (x + (v : Euc d))]
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le h1 (neg_le_neg hs)
  let b := Module.Free.chooseBasis ℤ Λ
  set F := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ Λ)
  have hfd : IsAddFundamentalDomain Λ F volume := ZLattice.isAddFundamentalDomain b volume
  have hFb : Bornology.IsBounded F := ZSpan.fundamentalDomain_isBounded _
  obtain ⟨r, hr0, hr⟩ := hFb.exists_pos_norm_le
  have : VAddInvariantMeasure Λ (Euc d) volume :=
    inferInstanceAs (VAddInvariantMeasure Λ.toAddSubgroup (Euc d) volume)
  -- the tail of `|y|^{-d}`
  set f : ℝ → ℝ := (Ioi (3 * r)).indicator fun t ↦ t ^ (-(d : ℝ)) with hf
  have hfm : Measurable f := Measurable.indicator (by fun_prop) measurableSet_Ioi
  have hf0 : ∀ t, 0 ≤ f t := fun t ↦ by
    refine indicator_nonneg (fun u hu ↦ ?_) t
    have : 0 < u := lt_trans (by positivity) hu
    positivity
  have hint : Integrable (fun y : Euc d ↦ f ‖y‖) := by
    refine ⟨(hfm.comp measurable_norm).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y ↦ hf0 _),
      ← lintegral_add_right_eq_self _ x, hfd.lintegral_eq_tsum'']
    have hle : ∀ v : Λ, ∫⁻ y in F, ENNReal.ofReal (f ‖(v +ᵥ y) + x‖) ≤
        ENNReal.ofReal (2 ^ d * ‖x + v‖ ^ (-(d : ℝ))) * volume F := by
      intro v
      rw [← setLIntegral_const]
      refine setLIntegral_mono measurable_const fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
      have hvy : (v +ᵥ y) + x = x + v + y := by
        rw [Submodule.vadd_def, vadd_eq_add]
        abel
      rw [hvy, hf]
      by_cases hm : ‖x + v + y‖ ∈ Ioi (3 * r)
      · rw [indicator_of_mem hm]
        have hy' := hr y hy
        have h3 : 3 * r < ‖x + v + y‖ := hm
        have h4 := norm_add_le (x + (v : Euc d)) y
        have h5 := norm_sub_le (x + (v : Euc d) + y) y
        rw [add_sub_cancel_right] at h5
        have h6 : 0 < ‖x + v‖ := by linarith
        have h7 : ‖x + v‖ / 2 ≤ ‖x + v + y‖ := by
          have h8 := norm_sub_norm_le (x + (v : Euc d)) (-y)
          rw [sub_neg_eq_add, norm_neg] at h8
          linarith
        refine (Real.rpow_le_rpow_of_nonpos (by positivity) h7
          (neg_nonpos.2 (Nat.cast_nonneg d))).trans_eq ?_
        rw [Real.div_rpow h6.le zero_le_two, Real.rpow_neg zero_le_two, Real.rpow_natCast,
          div_inv_eq_mul, mul_comm]
      · rw [indicator_of_notMem hm]
        positivity
    refine (tsum_le_tsum hle).trans_lt ?_
    rw [ENNReal.tsum_mul_right,
      ← ENNReal.ofReal_tsum_of_nonneg (fun v ↦ by positivity) (h'.mul_left _)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFb.measure_lt_top
  rw [integrable_fun_norm_addHaar volume, finrank_euclideanSpace_fin] at hint
  refine not_integrableOn_Ioi_inv (a := 3 * r) ?_
  refine IntegrableOn.congr_fun (hint.mono_set (Ioi_subset_Ioi (by positivity)))
    (fun t ht ↦ ?_) measurableSet_Ioi
  have ht0 : 0 < t := lt_trans (by positivity) ht
  rw [smul_eq_mul, hf, indicator_of_mem ht, Real.rpow_neg ht0.le, Real.rpow_natCast,
    ← div_eq_mul_inv, pow_sub₀ _ ht0.ne' hd, pow_one]
  field_simp

omit [IsZLattice ℝ Λ] in
/-- The first sum in (1) converges absolutely, for all `s` and `x`. -/
theorem summable_norm_nearTerm (s : ℂ) (x : Euc d) :
    Summable fun v : Λ ↦ ‖nearTerm s ‖x + v‖‖ := by
  exact summable_norm_nearTerm_of_summable (summable_exp_neg_norm_add_sq_half Λ x) s

/-- The second sum in (1) converges absolutely, uniformly in `x`. -/
theorem summable_norm_farTerm (s : ℂ) :
    Summable fun w : {w : dualLattice Λ // w ≠ 0} ↦ ‖farTerm d s ‖(w : Euc d)‖‖ := by
  exact summable_norm_farTerm_of_summable d (summable_exp_neg_norm_sq_half_ne_zero _) s

/-- For a fixed `x ∉ Λ`, `F_{s,Λ}(x)` is an entire function of `s`. -/
theorem differentiable_periodicRiesz {x : Euc d} (hx : x ∉ Λ) :
    Differentiable ℂ fun s ↦ periodicRiesz Λ s x := by
  refine (differentiable_tsum_nearTerm (norm_add_coe_ne_zero hx)
    (summable_exp_neg_norm_add_sq_half Λ x)).add ((differentiable_const _).mul ?_)
  exact differentiable_tsum_mul_farTerm d (fun w ↦ (norm_exp_two_pi_I_mul _).le)
    norm_coe_ne_zero (summable_exp_neg_norm_sq_half_ne_zero _)

end PeriodicRiesz
