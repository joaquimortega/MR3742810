/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Potential.Sums
import TauCeti.Algebra.Module.ZLattice.Summable

/-!
# Periodicity and regularity of the periodic Riesz potential

The properties of `F_{s,Λ}` (formula (1) of the paper) that the definition of the energies needs:
it is `Λ`-periodic, even, real for real `s`, continuous outside of `Λ` and measurable, and for
`s > 0` it is bounded below and tends to `+∞` at the points of `Λ`.

## Implementation notes

In `tendsto_periodicRiesz_nhdsWithin` the continuity of the other terms is not needed: for `s > 0`
all the near terms are nonnegative and the second sum is bounded.
-/

public section

open MeasureTheory Metric Set Filter Module Topology
open scoped ENNReal Real

namespace PeriodicRiesz

variable {d : ℕ}

/-- The map `w ↦ -w` of the nonzero vectors of a subgroup. -/
private def negNeZero (L : Submodule ℤ (Euc d)) : {w : L // w ≠ 0} ≃ {w : L // w ≠ 0} :=
  (Equiv.neg L).subtypeEquiv fun w ↦ by simp

private lemma coe_negNeZero (L : Submodule ℤ (Euc d)) (w : {w : L // w ≠ 0}) :
    ((negNeZero L w : L) : Euc d) = -((w : L) : Euc d) := by
  simp [negNeZero]

variable {Λ : Submodule ℤ (Euc d)} [DiscreteTopology Λ] [IsZLattice ℝ Λ]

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
    rw [exp_two_pi_I_inner_add_of_mem_dualLattice hv (w : dualLattice Λ).property]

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
      ((summable_integral_exp_neg_sq_mul_rpow_Ioi hsum (s.re / 2 - 1)).mul_left
        ‖(Complex.Gamma (s / 2))⁻¹‖)
      fun v x hx ↦ ?_
    · refine continuousOn_of_dominated (bound := fun t ↦ ‖(Complex.Gamma (s / 2))⁻¹‖ *
        (Real.exp (-((‖x₀ + v‖ / 2) ^ 2 * t)) * t ^ (s.re / 2 - 1)))
        (fun x _ ↦ Measurable.aestronglyMeasurable (by fun_prop)) (fun x hx ↦ ?_)
        ((integrableOn_exp_neg_sq_mul_rpow_Ioi (hpos v) _).const_mul _)
        (Eventually.of_forall fun t ↦ ?_)
      · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_)
        have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
        rw [norm_ofReal_mul_cpow_div_Gamma (Real.exp_pos _).le ht0]
        gcongr
        exact hlow v x hx
      · exact Continuous.continuousOn (by fun_prop)
    · refine (norm_nearTerm_le s _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      have hxv : ‖x + v‖ ≠ 0 := by
        have h1 := hlow v x hx
        have := hε.trans_le (hfar v)
        exact (lt_of_lt_of_le (by positivity) h1).ne'
      refine setIntegral_mono_on (integrableOn_exp_neg_sq_mul_rpow_Ioi hxv _)
        (integrableOn_exp_neg_sq_mul_rpow_Ioi (hpos v) _) measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
      gcongr
      exact hlow v x hx
  exact (hnear.continuousAt (ball_mem_nhds x₀ (half_pos hε))).add
    (continuousAt_const.mul (continuous_tsum_exp_mul_farTerm Λ s).continuousAt)

/-- For `s > 0` the real part of `nearTerm s r` tends to `+∞` as `r → 0⁺`. -/
private lemma tendsto_re_nearTerm_nhdsGT_zero {s : ℝ} (hs : 0 < s) :
    Tendsto (fun r : ℝ ↦ (nearTerm s r).re) (𝓝[>] 0) atTop := by
  have : 0 < Real.Gamma (s / 2) := Real.Gamma_pos_of_pos (half_pos hs)
  -- the term `v = 0` tends to `+∞`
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
      (integrableOn_exp_neg_sq_mul_rpow_Ioi hr0.ne' (s / 2 - 1)).div_const (Real.Gamma (s / 2))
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

/-- For `s > 0` all the near terms are nonnegative. -/
private lemma nearTerm_re_nonneg {s : ℝ} (hs : 0 < s) (r : ℝ) : 0 ≤ (nearTerm s r).re := by
  rw [nearTerm_ofReal, Complex.ofReal_re]
  refine setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
  have := Real.Gamma_pos_of_pos (half_pos hs)
  positivity

/-- The second sum of (1) is bounded, so `Re F_{s,Λ}(x)` is at least the first sum minus a
constant. -/
private lemma exists_re_tsum_nearTerm_sub_le (s : ℝ) :
    ∃ C : ℝ, ∀ x : Euc d, (∑' v : Λ, nearTerm s ‖x + v‖).re - C ≤ (periodicRiesz Λ s x).re := by
  refine ⟨(ZLattice.covolume Λ)⁻¹ *
    ∑' w : {w : dualLattice Λ // w ≠ 0}, ‖farTerm d s ‖(w : Euc d)‖‖, fun x ↦ ?_⟩
  have h2 := norm_tsum_le_tsum_norm (summable_norm_exp_mul_farTerm Λ s x)
  simp only [norm_mul, norm_exp_two_pi_I_mul, one_mul] at h2
  have h3 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h2)).1
  have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 (ZLattice.covolume_pos Λ volume).le)
  rw [mul_neg] at h4
  rw [periodicRiesz, ← Complex.ofReal_inv, Complex.add_re, Complex.re_ofReal_mul]
  linarith

/-- For `s > 0`, `F_{s,Λ}` tends to `+∞` at the points of the lattice. This is why the energy of a
configuration with two points equal modulo `Λ` is `+∞`. -/
theorem tendsto_periodicRiesz_nhdsWithin {s : ℝ} (hs : 0 < s) {v : Euc d} (hv : v ∈ Λ) :
    Tendsto (fun x ↦ (periodicRiesz Λ s x).re) (𝓝[≠] v) atTop := by
  obtain ⟨C, hC⟩ := exists_re_tsum_nearTerm_sub_le (Λ := Λ) s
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
    exact (sub_le_sub_right h1 C).trans (hC (x - v))
  have hnorm : Tendsto (fun x ↦ ‖x - v‖) (𝓝[≠] v) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun x ↦ ‖x - v‖) (𝓝 v) (𝓝 ‖v - v‖) :=
        (continuous_id.sub continuous_const).norm.tendsto v
      rw [sub_self, norm_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact norm_pos_iff.2 (sub_ne_zero.2 hx)
  exact tendsto_atTop_mono hle
    (tendsto_atTop_add_const_right _ (-C) ((tendsto_re_nearTerm_nhdsGT_zero hs).comp hnorm))

/-- For `s > 0`, `F_{s,Λ}` is bounded below. -/
theorem exists_le_periodicRiesz_re {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, ∀ x, C ≤ (periodicRiesz Λ s x).re := by
  obtain ⟨C, hC⟩ := exists_re_tsum_nearTerm_sub_le (Λ := Λ) s
  refine ⟨-C, fun x ↦ le_trans ?_ (hC x)⟩
  have h1 : 0 ≤ (∑' v : Λ, nearTerm s ‖x + v‖).re := by
    rw [Complex.re_tsum (summable_norm_nearTerm Λ s x).of_norm]
    exact tsum_nonneg fun v ↦ nearTerm_re_nonneg hs _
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
