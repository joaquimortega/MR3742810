/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Potential.Lattice
public import TauCeti.Analysis.Fourier.Poisson.Lattice
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# The periodic Riesz potential

Section 1.1 of the paper: convergence of the sums in (1), analytic continuation of the
Epstein–Hurwitz zeta function `ζ_Λ(s; x)`, and the properties of `F_{s,Λ}` that the definition of
the energies needs.

The module also exports what the Epstein zeta function needs: convergence and analyticity in `s` of
sums of `nearTerm` and `farTerm`, the splitting of `r^{-s}` at `t = 1`, Poisson summation for the
Gaussian over `Λ` (`tsum_exp_neg_mul_norm_add_sq`), and the resulting formula for the integrals
over `(0, 1]` (`tsum_integral_Ioc_exp_eq`).

## Implementation notes

* The analyticity in `s` of the two integrals is obtained from the differentiability of the Mellin
  transform, so no derivative under the integral sign is needed.
* The divergence for `s ≤ d` reduces to `s = d` and then to the non-integrability of `|y|^{-d}` at
  infinity, by tiling `ℝ^d` with translates of a fundamental domain.
* SIMPLIFICATION: in `tendsto_periodicRiesz_nhdsWithin` the continuity of the other terms is not
  needed; for `s > 0` all the near terms are nonnegative and the second sum is bounded.
* `summable_norm_nearTerm`, `periodicRiesz_add_mem` and `periodicRiesz_neg` do not use all the
  lattice instances of the section (`IsZLattice`, resp. also `DiscreteTopology`). The statements
  are frozen, so the hypotheses are kept and the section-variable linter reports them.
-/

public section

open MeasureTheory Metric Set Filter Module Topology
open scoped ENNReal Real

namespace PeriodicRiesz

variable {d : ℕ}

/-! ### Bounds for the two integrals of (1) -/

private lemma integrableOn_nearBound {r : ℝ} (hr : r ≠ 0) (p : ℝ) :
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

private lemma integrableOn_farBound (d : ℕ) {r : ℝ} (hr : r ≠ 0) (p : ℝ) :
    IntegrableOn (fun t ↦ (π / t) ^ ((d : ℝ) / 2) * Real.exp (-(π ^ 2 * r ^ 2 / t)) * t ^ p)
      (Ioc 0 1) := by
  obtain ⟨C, _, hC⟩ := exists_farIntegrand_le d hr p
  refine IntegrableOn.of_bound measure_Ioc_lt_top (by fun_prop) C ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht ↦ ?_)
  have ht0 : 0 < t := ht.1
  rw [Real.norm_of_nonneg (by positivity)]
  exact hC t ht

private lemma norm_ofReal_mul_cpow_div {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) (s : ℂ) :
    ‖(a : ℂ) * ((t : ℂ) ^ (s / 2 - 1) / Complex.Gamma (s / 2))‖ =
      ‖(Complex.Gamma (s / 2))⁻¹‖ * (a * t ^ (s.re / 2 - 1)) := by
  rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real,
    Real.norm_of_nonneg ha, norm_inv]
  simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]
  ring

private lemma norm_nearTerm_le (s : ℂ) (r : ℝ) :
    ‖nearTerm s r‖ ≤ ‖(Complex.Gamma (s / 2))⁻¹‖ *
      ∫ t in Ioi (1 : ℝ), Real.exp (-(r ^ 2 * t)) * t ^ (s.re / 2 - 1) := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  exact norm_ofReal_mul_cpow_div (Real.exp_pos _).le (zero_lt_one.trans ht) s

private lemma norm_farTerm_le (d : ℕ) (s : ℂ) (r : ℝ) :
    ‖farTerm d s r‖ ≤ ‖(Complex.Gamma (s / 2))⁻¹‖ *
      ∫ t in Ioc (0 : ℝ) 1, (π / t) ^ ((d : ℝ) / 2) * Real.exp (-(π ^ 2 * r ^ 2 / t)) *
        t ^ (s.re / 2 - 1) := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  have ht0 : 0 < t := ht.1
  exact norm_ofReal_mul_cpow_div (by positivity) ht0 s

private lemma eventually_one_le_sq {ι : Type*} {r : ι → ℝ}
    (h : Summable fun i ↦ Real.exp (-(r i ^ 2) / 2)) : ∀ᶠ i in cofinite, 1 ≤ r i ^ 2 := by
  filter_upwards [h.tendsto_cofinite_zero.eventually_lt_const (Real.exp_pos (-1 / 2))] with i hi
  rw [Real.exp_lt_exp] at hi
  linarith

private lemma summable_nearBound {ι : Type*} {r : ι → ℝ}
    (h : Summable fun i ↦ Real.exp (-(r i ^ 2) / 2)) (p : ℝ) :
    Summable fun i ↦ ∫ t in Ioi (1 : ℝ), Real.exp (-(r i ^ 2 * t)) * t ^ p := by
  have h2 : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have h0 : Real.sqrt (1 / 2) ≠ 0 := by positivity
  refine Summable.of_norm_bounded_eventually
    (h.mul_right (∫ t in Ioi (1 : ℝ), Real.exp (-(Real.sqrt (1 / 2) ^ 2 * t)) * t ^ p)) ?_
  filter_upwards [eventually_one_le_sq h] with i hi
  have hri : r i ≠ 0 := by
    intro h0'
    rw [h0'] at hi
    norm_num at hi
  have hnonneg : ∀ t ∈ Ioi (1 : ℝ), 0 ≤ Real.exp (-(r i ^ 2 * t)) * t ^ p := fun t ht ↦ by
    have : (0 : ℝ) < t := zero_lt_one.trans ht
    positivity
  rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi hnonneg), ← integral_const_mul]
  refine setIntegral_mono_on (integrableOn_nearBound hri p)
    ((integrableOn_nearBound h0 p).const_mul _) measurableSet_Ioi fun t ht ↦ ?_
  have ht1 : (1 : ℝ) < t := ht
  have : (0 : ℝ) < t := zero_lt_one.trans ht1
  rw [← mul_assoc, ← Real.exp_add, h2]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
  nlinarith [mul_nonneg (sub_nonneg.2 hi) (sub_nonneg.2 ht1.le)]

private lemma summable_farBound (d : ℕ) {ι : Type*} {r : ι → ℝ}
    (h : Summable fun i ↦ Real.exp (-(r i ^ 2) / 2)) (p : ℝ) :
    Summable fun i ↦ ∫ t in Ioc (0 : ℝ) 1,
      (π / t) ^ ((d : ℝ) / 2) * Real.exp (-(π ^ 2 * r i ^ 2 / t)) * t ^ p := by
  have h2 : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have h0 : Real.sqrt (1 / 2) ≠ 0 := by positivity
  refine Summable.of_norm_bounded_eventually (h.mul_right (∫ t in Ioc (0 : ℝ) 1,
    (π / t) ^ ((d : ℝ) / 2) * Real.exp (-(π ^ 2 * Real.sqrt (1 / 2) ^ 2 / t)) * t ^ p)) ?_
  filter_upwards [eventually_one_le_sq h] with i hi
  have hri : r i ≠ 0 := by
    intro h0'
    rw [h0'] at hi
    norm_num at hi
  have hnonneg : ∀ t ∈ Ioc (0 : ℝ) 1,
      0 ≤ (π / t) ^ ((d : ℝ) / 2) * Real.exp (-(π ^ 2 * r i ^ 2 / t)) * t ^ p := fun t ht ↦ by
    have : (0 : ℝ) < t := ht.1
    positivity
  rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioc hnonneg), ← integral_const_mul]
  refine setIntegral_mono_on (integrableOn_farBound d hri p)
    ((integrableOn_farBound d h0 p).const_mul _) measurableSet_Ioc fun t ht ↦ ?_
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
  ((summable_nearBound h (s.re / 2 - 1)).mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun i ↦ norm_nearTerm_le s (r i)

/-- The sum `∑_i farTerm d s r_i` converges absolutely if `∑_i e^{-r_i²/2}` converges. -/
theorem summable_norm_farTerm_of_summable (d : ℕ) {ι : Type*} {r : ι → ℝ}
    (h : Summable fun i ↦ Real.exp (-(r i ^ 2) / 2)) (s : ℂ) :
    Summable fun i ↦ ‖farTerm d s (r i)‖ :=
  ((summable_farBound d h (s.re / 2 - 1)).mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun i ↦ norm_farTerm_le d s (r i)

private lemma differentiable_one_div_Gamma_half :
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
    ((summable_nearBound h ((‖s‖ + 1) / 2)).mul_left M)
    (fun i ↦ (differentiable_nearTerm (hr i)).differentiableOn) isOpen_ball
    fun i z hz ↦ ?_).differentiableAt (isOpen_ball.mem_nhds hs)
  have hz' : z.re ≤ ‖s‖ + 1 :=
    (Complex.re_le_norm z).trans (mem_ball_zero_iff.1 hz).le
  have hpos : ∀ t ∈ Ioi (1 : ℝ), (0 : ℝ) < t := fun t ht ↦ zero_lt_one.trans ht
  refine (norm_nearTerm_le z (r i)).trans (mul_le_mul (hM z hz) ?_ ?_ hM0)
  · refine setIntegral_mono_on (integrableOn_nearBound (hr i) _)
      (integrableOn_nearBound (hr i) _) measurableSet_Ioi fun t ht ↦ ?_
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
    ((summable_farBound d h (-((‖s‖ + 1) / 2) - 1)).mul_left M)
    (fun i ↦ ((differentiable_farTerm d (hr i)).const_mul (c i)).differentiableOn) isOpen_ball
    fun i z hz ↦ ?_).differentiableAt (isOpen_ball.mem_nhds hs)
  have hz' : -(‖s‖ + 1) ≤ z.re := by
    have h1 := (abs_le.1 (Complex.abs_re_le_norm z)).1
    have h2 := mem_ball_zero_iff.1 hz
    linarith
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hc i)).trans ?_
  refine (norm_farTerm_le d z (r i)).trans (mul_le_mul (hM z hz) ?_ ?_ hM0)
  · refine setIntegral_mono_on (integrableOn_farBound d (hr i) _)
      (integrableOn_farBound d (hr i) _) measurableSet_Ioc fun t ht ↦ ?_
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

private lemma integrableOn_Ioc_exp_mul_cpow_div {a : ℝ} (ha : 0 ≤ a) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (Real.exp (-(a * t)) : ℂ) *
      ((t : ℂ) ^ (s / 2 - 1) / Complex.Gamma (s / 2))) (Ioc 0 1) := by
  refine Integrable.mono'
    ((integrableOn_Ioc_exp_mul_rpow a (p := s.re / 2 - 1) (by linarith) ha).const_mul
      ‖(Complex.Gamma (s / 2))⁻¹‖) ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    fun_prop
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht ↦ ?_)
    exact (norm_ofReal_mul_cpow_div (Real.exp_pos _).le ht.1 s).le

private lemma integral_Ioc_cpow {z : ℂ} (hz : -1 < z.re) :
    ∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ z = (z + 1)⁻¹ := by
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_cpow (Or.inl hz)]
  have h : z + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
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
    simp at this
    linarith
  have h1 : -1 < (s / 2 - 1).re := by
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]
    linarith
  rw [integral_div, integral_Ioc_cpow h1, sub_add_cancel, Complex.Gamma_add_one _ hs0,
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
    refine Integrable.mono' ((integrableOn_nearBound hr.ne' (s.re / 2 - 1)).const_mul
      ‖(Complex.Gamma (s / 2))⁻¹‖) (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_)
    exact (norm_ofReal_mul_cpow_div (Real.exp_pos _).le (zero_lt_one.trans ht) s).le
  rw [← hfull, ← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (integrableOn_Ioc_exp_mul_cpow_div hr2.le hs) hnear, add_comm]
  rfl

variable (Λ : Submodule ℤ (Euc d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

omit [IsZLattice ℝ Λ] in
private lemma summable_exp_lattice (x : Euc d) :
    Summable fun v : Λ ↦ Real.exp (-(‖x + v‖ ^ 2) / 2) := by
  refine (ZLattice.summable_exp_neg_mul_norm_add_sq Λ (c := 1 / 2) (by norm_num) x).congr
    fun v ↦ ?_
  congr 1
  ring

private lemma summable_exp_dual :
    Summable fun w : {w : dualLattice Λ // w ≠ 0} ↦
      Real.exp (-(‖(w : Euc d)‖ ^ 2) / 2) := by
  have h := (summable_exp_lattice (dualLattice Λ) 0).comp_injective
    (Subtype.val_injective (p := fun w : dualLattice Λ ↦ w ≠ 0))
  simpa only [Function.comp_def, zero_add] using h

/-! ### Poisson summation for the Gaussian -/

/-- **Poisson summation for the Gaussian** over the lattice `Λ`: for `t > 0`,
`∑_{v ∈ Λ} e^{-t|x+v|²} = |Λ|⁻¹ ∑_{w ∈ Λ^*} (π/t)^{d/2} e^{-π²|w|²/t} e^{2πi⟨x,w⟩}`. -/
theorem tsum_exp_neg_mul_norm_add_sq {t : ℝ} (ht : 0 < t) (x : Euc d) :
    ∑' v : Λ, (Real.exp (-(‖x + v‖ ^ 2 * t)) : ℂ) = ((ZLattice.covolume Λ : ℝ) : ℂ)⁻¹ *
      ∑' w : dualLattice Λ,
        (((π / t) ^ ((d : ℝ) / 2) * Real.exp (-(π ^ 2 * ‖(w : Euc d)‖ ^ 2 / t)) : ℝ) : ℂ) *
          Complex.exp (2 * π * Complex.I * (inner ℝ x (w : Euc d) : ℝ)) := by
  have hb : 0 < (t : ℂ).re := by simpa using ht
  have h := SchwartzMap.tsum_eq_tsum_dual_fourier (SchwartzMap.gaussian (V := Euc d) hb) Λ x
  rw [dualLattice_eq_dual]
  convert h using 1
  · refine tsum_congr fun v ↦ ?_
    rw [SchwartzMap.gaussian_apply, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  · congr 1
    refine tsum_congr fun w ↦ ?_
    rw [SchwartzMap.coe_gaussian, fourier_gaussian_innerProductSpace hb,
      finrank_euclideanSpace_fin, Complex.ofReal_mul, Complex.ofReal_exp,
      Complex.ofReal_cpow (by positivity)]
    congr 3 <;> push_cast <;> ring

private lemma summable_integral_exp_mul_rpow {s : ℂ} (hs : (d : ℝ) < s.re) (x : Euc d) :
    Summable fun v : Λ ↦
      ∫ t in Ioc (0 : ℝ) 1, Real.exp (-(‖x + v‖ ^ 2 * t)) * t ^ (s.re / 2 - 1) := by
  have hσ : 0 < s.re := (Nat.cast_nonneg d).trans_lt hs
  have h1 : Summable fun v : Λ ↦ ‖x + v‖ ^ (-s.re) := by
    have hrank : Module.finrank ℤ Λ = d := by
      rw [ZLattice.rank ℝ Λ, finrank_euclideanSpace_fin]
    refine (ZLattice.summable_norm_sub_rpow Λ (-s.re) (by rw [hrank]; linarith) (-x)).congr
      fun v ↦ ?_
    rw [sub_neg_eq_add, add_comm]
  refine Summable.of_norm_bounded_eventually (h1.mul_right (Real.Gamma (s.re / 2))) ?_
  filter_upwards [eventually_one_le_sq (summable_exp_lattice Λ x)] with v hv
  have hr : 0 < ‖x + v‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h ↦ ?_
    rw [← h] at hv
    norm_num at hv
  have hr2 : 0 < ‖x + v‖ ^ 2 := by positivity
  have hfull := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := s.re / 2) (by linarith) hr2
  have hpow : (1 / ‖x + v‖ ^ 2) ^ (s.re / 2) = ‖x + v‖ ^ (-s.re) := by
    rw [one_div, Real.inv_rpow hr2.le, ← Real.rpow_natCast, ← Real.rpow_mul hr.le,
      ← Real.rpow_neg hr.le]
    congr 1
    push_cast
    ring
  rw [← hpow, ← hfull, Real.norm_of_nonneg]
  · have hint : IntegrableOn (fun t : ℝ ↦ t ^ (s.re / 2 - 1) *
        Real.exp (-(‖x + v‖ ^ 2 * t))) (Ioi 0) := by
      refine Integrable.of_integral_ne_zero ?_
      rw [hfull]
      have := Real.Gamma_pos_of_pos (show 0 < s.re / 2 by linarith)
      positivity
    simp_rw [mul_comm (Real.exp _)]
    refine setIntegral_mono_set hint ?_ (Eventually.of_forall Ioc_subset_Ioi_self)
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_)
    have : (0 : ℝ) < t := ht
    positivity
  · refine setIntegral_nonneg measurableSet_Ioc fun t ht ↦ ?_
    have : (0 : ℝ) < t := ht.1
    positivity

/-- For `Re s > d` the integrals over `(0, 1]` of the Gaussians summed over `x + Λ` are, by Poisson
summation, the second sum of (1) plus `2π^{d/2} |Λ|⁻¹ / (Γ(s/2) (s - d))`, the term `w = 0`. The
point `x` may belong to `Λ`. -/
theorem tsum_integral_Ioc_exp_eq {s : ℂ} (hs : (d : ℝ) < s.re) (x : Euc d) :
    ∑' v : Λ, ∫ t in Ioc (0 : ℝ) 1, (Real.exp (-(‖x + v‖ ^ 2 * t)) : ℂ) *
        ((t : ℂ) ^ (s / 2 - 1) / Complex.Gamma (s / 2)) =
      ((ZLattice.covolume Λ : ℝ) : ℂ)⁻¹ * (∑' w : {w : dualLattice Λ // w ≠ 0},
        Complex.exp (2 * π * Complex.I * (inner ℝ x (w : Euc d) : ℝ)) *
          farTerm d s ‖(w : Euc d)‖) +
      2 * (π : ℂ) ^ ((d : ℂ) / 2) * ((ZLattice.covolume Λ : ℝ) : ℂ)⁻¹ /
        (Complex.Gamma (s / 2) * (s - d)) := by
  have hσ : 0 < s.re := (Nat.cast_nonneg d).trans_lt hs
  set V : ℂ := ((ZLattice.covolume Λ : ℝ) : ℂ)⁻¹
  set G : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (s / 2 - 1) / Complex.Gamma (s / 2) with hG
  set e : dualLattice Λ → ℂ := fun w ↦
    Complex.exp (2 * π * Complex.I * (inner ℝ x (w : Euc d) : ℝ)) with he
  set F : dualLattice Λ → ℝ → ℂ := fun w t ↦
    (((π / t) ^ ((d : ℝ) / 2) * Real.exp (-(π ^ 2 * ‖(w : Euc d)‖ ^ 2 / t)) : ℝ) : ℂ) * G t
    with hF
  have henorm : ∀ w, ‖e w‖ = 1 := fun w ↦ by
    simp only [he]
    rw [show 2 * (π : ℂ) * Complex.I * ((inner ℝ x (w : Euc d) : ℝ) : ℂ) =
      ((2 * π * inner ℝ x (w : Euc d) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  -- the Gaussian sum, integrated term by term
  have hstep1 : ∑' v : Λ, ∫ t in Ioc (0 : ℝ) 1, (Real.exp (-(‖x + v‖ ^ 2 * t)) : ℂ) * G t =
      ∫ t in Ioc (0 : ℝ) 1, ∑' v : Λ, (Real.exp (-(‖x + v‖ ^ 2 * t)) : ℂ) * G t := by
    refine integral_tsum_of_summable_integral_norm
      (fun v ↦ integrableOn_Ioc_exp_mul_cpow_div (sq_nonneg _) hσ) ?_
    refine ((summable_integral_exp_mul_rpow Λ hs x).mul_left
      ‖(Complex.Gamma (s / 2))⁻¹‖).congr fun v ↦ ?_
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
      (norm_ofReal_mul_cpow_div (Real.exp_pos _).le ht.1 s).symm
  -- Poisson summation under the integral
  have hstep2 : ∫ t in Ioc (0 : ℝ) 1, ∑' v : Λ, (Real.exp (-(‖x + v‖ ^ 2 * t)) : ℂ) * G t =
      V * ∫ t in Ioc (0 : ℝ) 1, ∑' w : dualLattice Λ, e w * F w t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [tsum_mul_right, tsum_exp_neg_mul_norm_add_sq Λ ht.1 x, mul_assoc, ← tsum_mul_right]
    congr 1
    refine tsum_congr fun w ↦ ?_
    simp only [he, hF]
    ring
  -- the term `w = 0`
  set z : ℂ := (s - d) / 2 - 1 with hz
  have hzre : -1 < z.re := by
    simp only [hz, Complex.sub_re, Complex.div_ofNat_re, Complex.natCast_re, Complex.one_re]
    linarith
  have hF0 : ∀ t ∈ Ioc (0 : ℝ) 1, e 0 * F 0 t =
      (π : ℂ) ^ ((d : ℂ) / 2) / Complex.Gamma (s / 2) * (t : ℂ) ^ z := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht.1
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0.ne'
    have h1 : (((π / t) ^ ((d : ℝ) / 2) : ℝ) : ℂ) =
        (π : ℂ) ^ ((d : ℂ) / 2) * (t : ℂ) ^ (-((d : ℂ) / 2)) := by
      rw [div_eq_mul_inv, Real.mul_rpow Real.pi_pos.le (by positivity), Real.inv_rpow ht0.le,
        ← Real.rpow_neg ht0.le, Complex.ofReal_mul, Complex.ofReal_cpow Real.pi_pos.le,
        Complex.ofReal_cpow ht0.le]
      push_cast
      ring
    have h2 : (t : ℂ) ^ z = (t : ℂ) ^ (-((d : ℂ) / 2)) * (t : ℂ) ^ (s / 2 - 1) := by
      rw [← Complex.cpow_add _ _ htC]
      congr 1
      rw [hz]
      ring
    have h3 : e 0 = 1 := by simp [he]
    have h4 : Real.exp (-(π ^ 2 * ‖((0 : dualLattice Λ) : Euc d)‖ ^ 2 / t)) = 1 := by simp
    simp only [h3, hF, h4, mul_one, one_mul, h1, h2, hG]
    ring
  have hF0int : IntegrableOn (fun t ↦ e 0 * F 0 t) (Ioc 0 1) := by
    have h : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ z) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_cpow' hzre)
    refine IntegrableOn.congr_fun (h.const_mul
      ((π : ℂ) ^ ((d : ℂ) / 2) / Complex.Gamma (s / 2))) (fun t ht ↦ ?_) measurableSet_Ioc
    exact (hF0 t ht).symm
  have hF0val : ∫ t in Ioc (0 : ℝ) 1, e 0 * F 0 t =
      2 * (π : ℂ) ^ ((d : ℂ) / 2) / (Complex.Gamma (s / 2) * (s - d)) := by
    rw [setIntegral_congr_fun measurableSet_Ioc hF0, integral_const_mul, integral_Ioc_cpow hzre,
      show z + 1 = (s - d) / 2 by rw [hz]; ring, inv_div]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  -- integrability and norms of the other terms
  have hFint : ∀ w : dualLattice Λ, IntegrableOn (fun t ↦ e w * F w t) (Ioc 0 1) := by
    intro w
    by_cases hw : w = 0
    · rw [hw]; exact hF0int
    have hw' : ‖(w : Euc d)‖ ≠ 0 := by
      rw [Ne, norm_eq_zero, ZeroMemClass.coe_eq_zero]; exact hw
    refine Integrable.const_mul ?_ _
    refine Integrable.mono' ((integrableOn_farBound d hw' (s.re / 2 - 1)).const_mul
      ‖(Complex.Gamma (s / 2))⁻¹‖) (Measurable.aestronglyMeasurable ?_) ?_
    · simp only [hF, hG]
      fun_prop
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht ↦ ?_)
      have ht0 : (0 : ℝ) < t := ht.1
      exact (norm_ofReal_mul_cpow_div (by positivity) ht0 s).le
  have hFsum : Summable fun w : dualLattice Λ ↦ ∫ t in Ioc (0 : ℝ) 1, ‖e w * F w t‖ := by
    have h := summable_exp_lattice (dualLattice Λ) 0
    simp only [zero_add] at h
    refine ((summable_farBound d h (s.re / 2 - 1)).mul_left
      ‖(Complex.Gamma (s / 2))⁻¹‖).congr fun w ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : (0 : ℝ) < t := ht.1
    rw [norm_mul, henorm, one_mul]
    exact (norm_ofReal_mul_cpow_div (by positivity) ht0 s).symm
  have hsum : Summable fun w : dualLattice Λ ↦ ∫ t in Ioc (0 : ℝ) 1, e w * F w t :=
    Summable.of_norm_bounded hFsum fun w ↦ norm_integral_le_integral_norm _
  have hterm : ∀ w : dualLattice Λ, ∫ t in Ioc (0 : ℝ) 1, e w * F w t =
      e w * farTerm d s ‖(w : Euc d)‖ := fun w ↦ by
    rw [integral_const_mul]
    rfl
  rw [hstep1, hstep2, ← integral_tsum_of_summable_integral_norm hFint hFsum,
    ← hsum.tsum_subtype_add_tsum_subtype_compl {0}, tsum_singleton (0 : dualLattice Λ)
      (fun w ↦ ∫ t in Ioc (0 : ℝ) 1, e w * F w t), hF0val, mul_add, add_comm]
  congr 1
  · congr 1
    exact tsum_congr fun w ↦ hterm w
  · ring

/-! ### Real values and reindexing -/

omit [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
private lemma norm_add_ne_zero {x : Euc d} (hx : x ∉ Λ) (v : Λ) : ‖x + v‖ ≠ 0 := by
  rw [Ne, norm_eq_zero, add_eq_zero_iff_eq_neg]
  intro h
  exact hx (h ▸ neg_mem v.property)

private lemma nearTerm_ofReal (s r : ℝ) :
    nearTerm s r = ((∫ t in Ioi (1 : ℝ), Real.exp (-(r ^ 2 * t)) *
      (t ^ (s / 2 - 1) / Real.Gamma (s / 2)) : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
  rw [show (s : ℂ) / 2 = ((s / 2 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]
  push_cast [Complex.ofReal_cpow ht0.le]
  rfl

private lemma farTerm_ofReal (d : ℕ) (s r : ℝ) :
    farTerm d s r = ((∫ t in Ioc (0 : ℝ) 1,
      (π / t) ^ ((d : ℝ) / 2) * Real.exp (-(π ^ 2 * r ^ 2 / t)) *
        (t ^ (s / 2 - 1) / Real.Gamma (s / 2)) : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  have ht0 : (0 : ℝ) < t := ht.1
  rw [show (s : ℂ) / 2 = ((s / 2 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]
  push_cast [Complex.ofReal_cpow ht0.le]
  rfl

/-- For real `s` the values of `nearTerm` are real. -/
theorem nearTerm_im (s r : ℝ) : (nearTerm s r).im = 0 := by
  rw [nearTerm_ofReal, Complex.ofReal_im]

/-- For real `s` the values of `farTerm` are real. -/
theorem farTerm_im (d : ℕ) (s r : ℝ) : (farTerm d s r).im = 0 := by
  rw [farTerm_ofReal, Complex.ofReal_im]

private lemma nearTerm_re_nonneg {s : ℝ} (hs : 0 < s) (r : ℝ) : 0 ≤ (nearTerm s r).re := by
  rw [nearTerm_ofReal, Complex.ofReal_re]
  refine setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
  have := Real.Gamma_pos_of_pos (half_pos hs)
  positivity

/-- The map `w ↦ -w` of the nonzero vectors of a subgroup. -/
private def negNeZero (L : Submodule ℤ (Euc d)) : {w : L // w ≠ 0} ≃ {w : L // w ≠ 0} :=
  (Equiv.neg L).subtypeEquiv fun w ↦ by simp

private lemma coe_negNeZero (L : Submodule ℤ (Euc d)) (w : {w : L // w ≠ 0}) :
    ((negNeZero L w : L) : Euc d) = -((w : L) : Euc d) := by
  simp [negNeZero]

private lemma norm_exp_two_pi_I_mul (a : ℝ) : ‖Complex.exp (2 * π * Complex.I * (a : ℂ))‖ = 1 := by
  rw [show 2 * (π : ℂ) * Complex.I * (a : ℂ) = ((2 * π * a : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma summable_norm_fourierSide (s : ℂ) (x : Euc d) :
    Summable fun w : {w : dualLattice Λ // w ≠ 0} ↦
      ‖Complex.exp (2 * π * Complex.I * (inner ℝ x (w : Euc d) : ℝ)) *
        farTerm d s ‖(w : Euc d)‖‖ := by
  refine (summable_norm_farTerm_of_summable d (summable_exp_dual Λ) s).congr fun w ↦ ?_
  rw [norm_mul, norm_exp_two_pi_I_mul, one_mul]

/-! ### The periodic Riesz potential -/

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
    filter_upwards [eventually_one_le_sq (summable_exp_lattice Λ x)] with v hv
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
  exact summable_norm_nearTerm_of_summable (summable_exp_lattice Λ x) s

/-- The second sum in (1) converges absolutely, uniformly in `x`. -/
theorem summable_norm_farTerm (s : ℂ) :
    Summable fun w : {w : dualLattice Λ // w ≠ 0} ↦ ‖farTerm d s ‖(w : Euc d)‖‖ := by
  exact summable_norm_farTerm_of_summable d (summable_exp_dual Λ) s

/-- For a fixed `x ∉ Λ`, `F_{s,Λ}(x)` is an entire function of `s`. -/
theorem differentiable_periodicRiesz {x : Euc d} (hx : x ∉ Λ) :
    Differentiable ℂ fun s ↦ periodicRiesz Λ s x := by
  refine (differentiable_tsum_nearTerm (norm_add_ne_zero Λ hx)
    (summable_exp_lattice Λ x)).add ((differentiable_const _).mul ?_)
  refine differentiable_tsum_mul_farTerm d (fun w ↦ (norm_exp_two_pi_I_mul _).le)
    (fun w ↦ ?_) (summable_exp_dual Λ)
  rw [Ne, norm_eq_zero, ZeroMemClass.coe_eq_zero]
  exact w.property

/-- `F_{s,Λ}(x) = ζ_Λ(s; x) + 2π^{d/2} |Λ|⁻¹ / (Γ(s/2) (d - s))` for `Re s > d`. With
`differentiable_periodicRiesz` this is the analytic continuation of `ζ_Λ(s; x)` to `ℂ \ {d}`. -/
theorem periodicRiesz_eq_epsteinHurwitz_add {s : ℂ} (hs : (d : ℝ) < s.re) {x : Euc d}
    (hx : x ∉ Λ) :
    periodicRiesz Λ s x = epsteinHurwitz Λ s x +
      2 * (π : ℂ) ^ ((d : ℂ) / 2) * ((ZLattice.covolume Λ : ℝ) : ℂ)⁻¹ /
        (Complex.Gamma (s / 2) * (d - s)) := by
  have hσ : 0 < s.re := (Nat.cast_nonneg d).trans_lt hs
  have hnear : Summable fun v : Λ ↦ nearTerm s ‖x + v‖ :=
    (summable_norm_nearTerm Λ s x).of_norm
  have hzeta : Summable fun v : Λ ↦ ((‖x + v‖ : ℝ) : ℂ) ^ (-s) :=
    (summable_norm_epsteinHurwitz Λ hs x).of_norm
  have hsplit : ∀ v : Λ, ((‖x + v‖ : ℝ) : ℂ) ^ (-s) = nearTerm s ‖x + v‖ +
      ∫ t in Ioc (0 : ℝ) 1, (Real.exp (-(‖x + v‖ ^ 2 * t)) : ℂ) *
        ((t : ℂ) ^ (s / 2 - 1) / Complex.Gamma (s / 2)) := fun v ↦
    cpow_neg_eq_nearTerm_add (lt_of_le_of_ne (norm_nonneg _) (norm_add_ne_zero Λ hx v).symm) hσ
  have hfar : Summable fun v : Λ ↦ ∫ t in Ioc (0 : ℝ) 1,
      (Real.exp (-(‖x + v‖ ^ 2 * t)) : ℂ) *
        ((t : ℂ) ^ (s / 2 - 1) / Complex.Gamma (s / 2)) :=
    (hzeta.sub hnear).congr fun v ↦ by rw [hsplit v, add_sub_cancel_left]
  rw [periodicRiesz, epsteinHurwitz, tsum_congr hsplit, hnear.tsum_add hfar,
    tsum_integral_Ioc_exp_eq Λ hs x,
    show (s : ℂ) - d = -(d - s) by ring, mul_neg, div_neg]
  ring

variable {Λ}

omit [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
/-- `F_{s,Λ}` is `Λ`-periodic. -/
theorem periodicRiesz_add_mem (s : ℂ) (x : Euc d) {v : Euc d} (hv : v ∈ Λ) :
    periodicRiesz Λ s (x + v) = periodicRiesz Λ s x := by
  unfold periodicRiesz
  congr 1
  · rw [← (Equiv.addLeft (⟨v, hv⟩ : Λ)).tsum_eq fun u : Λ ↦ nearTerm s ‖x + u‖]
    refine tsum_congr fun u ↦ ?_
    simp [add_assoc]
  · congr 1
    refine tsum_congr fun w ↦ ?_
    congr 1
    obtain ⟨n, hn⟩ := (w : dualLattice Λ).property v hv
    rw [inner_add_left, real_inner_comm _ v, hn]
    push_cast
    rw [mul_add, Complex.exp_add, mul_comm (2 * (π : ℂ) * Complex.I) (n : ℂ),
      Complex.exp_int_mul_two_pi_mul_I, mul_one]

omit [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
/-- `F_{s,Λ}` is even. -/
theorem periodicRiesz_neg (s : ℂ) (x : Euc d) : periodicRiesz Λ s (-x) = periodicRiesz Λ s x := by
  unfold periodicRiesz
  congr 1
  · rw [← (Equiv.neg Λ).tsum_eq fun u : Λ ↦ nearTerm s ‖-x + u‖]
    refine tsum_congr fun u ↦ ?_
    rw [Equiv.neg_apply, Submodule.coe_neg, ← neg_add, norm_neg]
  · congr 1
    rw [← (negNeZero (dualLattice Λ)).tsum_eq fun w : {w : dualLattice Λ // w ≠ 0} ↦
      Complex.exp (2 * π * Complex.I * (inner ℝ (-x) (w : Euc d) : ℝ)) *
        farTerm d s ‖(w : Euc d)‖]
    refine tsum_congr fun w ↦ ?_
    rw [coe_negNeZero, inner_neg_neg, norm_neg]

omit [IsZLattice ℝ Λ] in
/-- For real `s` the values of `F_{s,Λ}` are real. -/
theorem periodicRiesz_im (s : ℝ) (x : Euc d) : (periodicRiesz Λ s x).im = 0 := by
  have h1 : (∑' v : Λ, nearTerm s ‖x + v‖).im = 0 := by
    rw [Complex.im_tsum (summable_norm_nearTerm Λ s x).of_norm]
    simp [nearTerm_im]
  have h2 : (∑' w : {w : dualLattice Λ // w ≠ 0},
      Complex.exp (2 * π * Complex.I * (inner ℝ x (w : Euc d) : ℝ)) *
        farTerm d s ‖(w : Euc d)‖).im = 0 := by
    rw [← Complex.conj_eq_iff_im, Complex.conj_tsum]
    conv_rhs => rw [← (negNeZero (dualLattice Λ)).tsum_eq]
    refine tsum_congr fun w ↦ ?_
    rw [map_mul, ← Complex.exp_conj, coe_negNeZero, norm_neg, inner_neg_right,
      Complex.conj_eq_iff_im.2 (farTerm_im d s _)]
    congr 2
    simp [map_ofNat]
  rw [periodicRiesz, ← Complex.ofReal_inv, Complex.add_im, Complex.im_ofReal_mul, h1, h2,
    mul_zero, add_zero]

/-- `F_{s,Λ}` is continuous outside of the lattice. -/
theorem continuousOn_periodicRiesz (s : ℂ) :
    ContinuousOn (periodicRiesz Λ s) (Λ : Set (Euc d))ᶜ := by
  refine continuousOn_of_forall_continuousAt fun x₀ hx₀ ↦ ?_
  have hcl : IsClosed (Λ : Set (Euc d)) :=
    Λ.toAddSubgroup.isClosed_of_discreteTopology
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl x₀ hx₀
  have hfar : ∀ v : Λ, ε ≤ ‖x₀ + v‖ := by
    intro v
    by_contra h
    refine hball (?_ : -(v : Euc d) ∈ ball x₀ ε) (neg_mem v.property)
    rw [mem_ball, dist_eq_norm, norm_sub_rev, sub_neg_eq_add]
    exact not_le.1 h
  have hnear : ContinuousOn (fun x : Euc d ↦ ∑' v : Λ, nearTerm s ‖x + v‖) (ball x₀ (ε / 2)) := by
    have hlow : ∀ (v : Λ), ∀ x ∈ ball x₀ (ε / 2), ‖x₀ + v‖ / 2 ≤ ‖x + v‖ := by
      intro v x hx
      rw [mem_ball, dist_eq_norm] at hx
      have h1 := norm_sub_le (x + (v : Euc d)) (x - x₀)
      rw [show x + (v : Euc d) - (x - x₀) = x₀ + v by abel] at h1
      linarith [hfar v]
    have hpos : ∀ v : Λ, ‖x₀ + v‖ / 2 ≠ 0 := fun v ↦ by
      have := hε.trans_le (hfar v)
      positivity
    have hsum : Summable fun v : Λ ↦ Real.exp (-((‖x₀ + v‖ / 2) ^ 2) / 2) := by
      refine (ZLattice.summable_exp_neg_mul_norm_add_sq Λ (c := 1 / 8) (by norm_num) x₀).congr
        fun v ↦ ?_
      congr 1
      ring
    refine continuousOn_tsum (fun v ↦ ?_)
      ((summable_nearBound hsum (s.re / 2 - 1)).mul_left ‖(Complex.Gamma (s / 2))⁻¹‖)
      fun v x hx ↦ ?_
    · refine continuousOn_of_dominated (bound := fun t ↦ ‖(Complex.Gamma (s / 2))⁻¹‖ *
        (Real.exp (-((‖x₀ + v‖ / 2) ^ 2 * t)) * t ^ (s.re / 2 - 1)))
        (fun x _ ↦ Measurable.aestronglyMeasurable (by fun_prop)) (fun x hx ↦ ?_)
        ((integrableOn_nearBound (hpos v) _).const_mul _) (Eventually.of_forall fun t ↦ ?_)
      · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_)
        have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
        rw [norm_ofReal_mul_cpow_div (Real.exp_pos _).le ht0]
        gcongr
        exact hlow v x hx
      · exact Continuous.continuousOn (by fun_prop)
    · refine (norm_nearTerm_le s _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      have hxv : ‖x + v‖ ≠ 0 := by
        have h1 := hlow v x hx
        have := hε.trans_le (hfar v)
        exact (lt_of_lt_of_le (by positivity) h1).ne'
      refine setIntegral_mono_on (integrableOn_nearBound hxv _)
        (integrableOn_nearBound (hpos v) _) measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
      gcongr
      exact hlow v x hx
  have hfour : Continuous fun x : Euc d ↦ ∑' w : {w : dualLattice Λ // w ≠ 0},
      Complex.exp (2 * π * Complex.I * (inner ℝ x (w : Euc d) : ℝ)) *
        farTerm d s ‖(w : Euc d)‖ := by
    refine continuous_tsum (fun w ↦ by fun_prop) (summable_norm_farTerm Λ s) fun w x ↦ ?_
    rw [norm_mul, norm_exp_two_pi_I_mul, one_mul]
  exact (hnear.continuousAt (ball_mem_nhds x₀ (half_pos hε))).add
    (continuousAt_const.mul hfour.continuousAt)

/-- For `s > 0`, `F_{s,Λ}` tends to `+∞` at the points of the lattice. This is why the energy of a
configuration with two points equal modulo `Λ` is `+∞`. -/
theorem tendsto_periodicRiesz_nhdsWithin {s : ℝ} (hs : 0 < s) {v : Euc d} (hv : v ∈ Λ) :
    Tendsto (fun x ↦ (periodicRiesz Λ s x).re) (𝓝[≠] v) atTop := by
  have : 0 < Real.Gamma (s / 2) := Real.Gamma_pos_of_pos (half_pos hs)
  -- the term `v = 0` tends to `+∞`
  have hnear : Tendsto (fun r : ℝ ↦ (nearTerm s r).re) (𝓝[>] 0) atTop := by
    set c : ℝ := Real.exp (-1) / Real.Gamma (s / 2) / (s / 2) with hc
    have hc0 : 0 < c := by positivity
    have hlim : Tendsto (fun r : ℝ ↦ c * (r ^ (-s) - 1)) (𝓝[>] 0) atTop :=
      (tendsto_atTop_add_const_right _ (-1)
        (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.2 hs))).const_mul_atTop hc0
    refine tendsto_atTop_mono' _ ?_ hlim
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with r hr
    obtain ⟨hr0, hr1⟩ := hr
    have hr2 : 0 < r ^ 2 := by positivity
    set T : ℝ := (r ^ 2)⁻¹ with hT
    have hT1 : 1 ≤ T := (one_le_inv₀ hr2).2 (pow_le_one₀ hr0.le hr1.le)
    have hTs : T ^ (s / 2) = r ^ (-s) := by
      rw [hT, Real.inv_rpow hr2.le, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le,
        ← Real.rpow_neg hr0.le]
      congr 1
      push_cast
      ring
    have hint : IntegrableOn (fun t ↦ Real.exp (-(r ^ 2 * t)) *
        (t ^ (s / 2 - 1) / Real.Gamma (s / 2))) (Ioi 1) := by
      have h1 : IntegrableOn (fun t ↦ Real.exp (-(r ^ 2 * t)) * t ^ (s / 2 - 1) /
          Real.Gamma (s / 2)) (Ioi 1) :=
        (integrableOn_nearBound hr0.ne' (s / 2 - 1)).div_const (Real.Gamma (s / 2))
      refine h1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
      simp only [mul_div_assoc]
    have hlow : ∫ t in Ioc 1 T, Real.exp (-1) / Real.Gamma (s / 2) * t ^ (s / 2 - 1) =
        c * (r ^ (-s) - 1) := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hT1,
        integral_rpow (Or.inl (by linarith)), sub_add_cancel, hTs, Real.one_rpow, hc]
      ring
    rw [nearTerm_ofReal, Complex.ofReal_re, ← hlow]
    refine (setIntegral_mono_on ?_ (hint.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
      fun t ht ↦ ?_).trans (setIntegral_mono_set hint ?_
        (Eventually.of_forall Ioc_subset_Ioi_self))
    · refine IntegrableOn.mono_set ?_ (Ioc_subset_Icc_self (a := 1) (b := T))
      refine (ContinuousOn.integrableOn_compact isCompact_Icc ?_)
      refine continuousOn_const.mul (continuousOn_id.rpow_const fun t ht ↦ Or.inl ?_)
      exact (zero_lt_one.trans_le ht.1).ne'
    · have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht.1
      have h1 : r ^ 2 * t ≤ 1 := by
        have := mul_le_mul_of_nonneg_left ht.2 hr2.le
        rwa [hT, mul_inv_cancel₀ hr2.ne'] at this
      rw [div_mul_eq_mul_div, ← mul_div_assoc]
      gcongr
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_)
      have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
      positivity
  -- the other terms are bounded below
  set C : ℝ := (ZLattice.covolume Λ)⁻¹ *
    ∑' w : {w : dualLattice Λ // w ≠ 0}, ‖farTerm d s ‖(w : Euc d)‖‖ with hC
  have hle : ∀ x, (nearTerm s ‖x - v‖).re - C ≤ (periodicRiesz Λ s x).re := by
    intro x
    have hper : periodicRiesz Λ s x = periodicRiesz Λ s (x - v) := by
      rw [← periodicRiesz_add_mem (Λ := Λ) s (x - v) hv, sub_add_cancel]
    rw [hper]
    have hsum := (summable_norm_nearTerm Λ s (x - v)).of_norm
    have h1 : (nearTerm s ‖x - v‖).re ≤ (∑' u : Λ, nearTerm s ‖x - v + u‖).re := by
      rw [Complex.re_tsum hsum]
      have := (Complex.hasSum_re hsum.hasSum).summable.le_tsum (0 : Λ)
        fun u _ ↦ nearTerm_re_nonneg hs _
      simpa using this
    have h2 := norm_tsum_le_tsum_norm (summable_norm_fourierSide Λ s (x - v))
    simp only [norm_mul, norm_exp_two_pi_I_mul, one_mul] at h2
    have h3 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h2)).1
    have h4 := mul_le_mul_of_nonneg_left h3
      (inv_nonneg.2 (ZLattice.covolume_pos Λ volume).le)
    rw [mul_neg, ← hC] at h4
    rw [periodicRiesz, ← Complex.ofReal_inv, Complex.add_re, Complex.re_ofReal_mul]
    linarith
  have hnorm : Tendsto (fun x ↦ ‖x - v‖) (𝓝[≠] v) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun x ↦ ‖x - v‖) (𝓝 v) (𝓝 ‖v - v‖) :=
        (continuous_id.sub continuous_const).norm.tendsto v
      rw [sub_self, norm_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact norm_pos_iff.2 (sub_ne_zero.2 hx)
  exact tendsto_atTop_mono hle
    (tendsto_atTop_add_const_right _ (-C) (hnear.comp hnorm))

/-- For `s > 0`, `F_{s,Λ}` is bounded below. -/
theorem exists_le_periodicRiesz_re {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, ∀ x, C ≤ (periodicRiesz Λ s x).re := by
  refine ⟨-((ZLattice.covolume Λ)⁻¹ *
    ∑' w : {w : dualLattice Λ // w ≠ 0}, ‖farTerm d s ‖(w : Euc d)‖‖), fun x ↦ ?_⟩
  have h1 : 0 ≤ (∑' v : Λ, nearTerm s ‖x + v‖).re := by
    rw [Complex.re_tsum (summable_norm_nearTerm Λ s x).of_norm]
    exact tsum_nonneg fun v ↦ nearTerm_re_nonneg hs _
  have h2 := norm_tsum_le_tsum_norm (summable_norm_fourierSide Λ s x)
  simp only [norm_mul, norm_exp_two_pi_I_mul, one_mul] at h2
  have h3 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h2)).1
  have h4 := mul_le_mul_of_nonneg_left h3
    (inv_nonneg.2 (ZLattice.covolume_pos Λ volume).le)
  rw [mul_neg] at h4
  rw [periodicRiesz, ← Complex.ofReal_inv, Complex.add_re, Complex.re_ofReal_mul]
  linarith

/-- `F_{s,Λ}` is a measurable function. -/
theorem measurable_periodicRiesz (s : ℂ) : Measurable (periodicRiesz Λ s) := by
  have hcount : (Λ : Set (Euc d)).Countable := Set.countable_coe_iff.1 (inferInstanceAs
    (Countable Λ))
  have : Countable (Λ : Set (Euc d)) := hcount.to_subtype
  refine measurable_of_restrict_of_restrict_compl hcount.measurableSet
    (measurable_of_countable _) ?_
  exact (continuousOn_iff_continuous_domRestrict.1 (continuousOn_periodicRiesz s)).measurable

end PeriodicRiesz
