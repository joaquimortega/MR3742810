/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Potential.Basic

/-!
# The Fourier coefficients of the periodic Riesz potential

The computation in the proof of Theorem 1: the integrals of `F_{s,Λ}(u) e^{2πi⟨u, η⟩}` over the
torus, `η ∈ Λ^*`, for `0 < s < d`. The case `η = 0` is the formula before (3).

## Implementation notes

* SIMPLIFICATION: in the first sum of (1) the character is `Λ`-periodic, so unfolding is applied to
  `x ↦ nearTerm s ‖x‖ e^{2πi⟨x, η⟩}`; only the Fubini theorem on `ℝ^d × (1, ∞)` is needed, and no
  separate interchange of the lattice sum with the integral.
* NOTEBOOK: in the proof of Theorem 1 the paper says that "the sums converge uniformly". This is
  false on `Ω` for the first sum of (1), whose terms with `u + v` near `0` are unbounded. The
  interchange is justified by absolute integrability, which uses `s < d`.
-/

public section

open MeasureTheory Metric Set Filter Module Topology
open scoped ENNReal Real

namespace PeriodicRiesz

variable {d : ℕ}

/-- `∫_0^∞ e^{-c²/t} t^α dt = c^{2α+2} Γ(-α-1)` for `α < -1` and `c > 0`. -/
theorem integral_exp_neg_sq_div_mul_rpow {c α : ℝ} (hc : 0 < c) (hα : α < -1) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(c ^ 2 / t)) * t ^ α) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Real.exp (-(c ^ 2 / t)) * t ^ α =
        c ^ (2 * α + 2) * Real.Gamma (-α - 1) := by
  have ha : 0 < -α - 1 := by linarith
  have hc2 : 0 < c ^ 2 := by positivity
  have hsub : ∀ x ∈ Ioi (0 : ℝ),
      (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) •
          (Real.exp (-(c ^ 2 / x ^ (-1 : ℝ))) * (x ^ (-1 : ℝ)) ^ α) =
        x ^ (-α - 1 - 1) * Real.exp (-(c ^ 2 * x)) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    rw [← Real.rpow_mul hx0.le, Real.rpow_neg_one, div_inv_eq_mul, smul_eq_mul, abs_neg, abs_one,
      one_mul, mul_left_comm, ← Real.rpow_add hx0, mul_comm]
    ring_nf
  have hval : ∫ t in Ioi (0 : ℝ), Real.exp (-(c ^ 2 / t)) * t ^ α =
      c ^ (2 * α + 2) * Real.Gamma (-α - 1) := by
    rw [← integral_comp_rpow_Ioi (fun t ↦ Real.exp (-(c ^ 2 / t)) * t ^ α)
        (p := -1) (by norm_num), setIntegral_congr_fun measurableSet_Ioi hsub,
      Real.integral_rpow_mul_exp_neg_mul_Ioi ha hc2]
    congr 1
    rw [one_div, Real.inv_rpow hc2.le, ← Real.rpow_neg hc2.le, ← Real.rpow_natCast c 2,
      ← Real.rpow_mul hc.le]
    congr 1
    push_cast
    ring
  refine ⟨Integrable.of_integral_ne_zero ?_, hval⟩
  rw [hval]
  exact (mul_pos (Real.rpow_pos_of_pos hc _) (Real.Gamma_pos_of_pos ha)).ne'

/-- `∫_1^∞ (π/t)^{d/2} t^{s/2-1} dt = 2π^{d/2} / (d - s)` for `s < d`. -/
theorem integral_pi_div_rpow_mul_rpow {s : ℝ} (hsd : s < d) :
    ∫ t in Ioi (1 : ℝ), (π / t) ^ ((d : ℝ) / 2) * t ^ (s / 2 - 1) =
      2 * π ^ ((d : ℝ) / 2) / (d - s) := by
  have h : ∀ t ∈ Ioi (1 : ℝ), (π / t) ^ ((d : ℝ) / 2) * t ^ (s / 2 - 1) =
      π ^ ((d : ℝ) / 2) * t ^ ((s - d) / 2 - 1) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
    rw [Real.div_rpow Real.pi_pos.le ht0.le, div_mul_eq_mul_div, mul_div_assoc,
      ← Real.rpow_sub ht0]
    ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi h, integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow, sub_add_cancel]
  have h1 : (d : ℝ) - s ≠ 0 := by linarith
  have h2 : s - d ≠ 0 := by linarith
  field_simp
  ring

/-- The factor `t^{s/2-1} / Γ(s/2)` of the integrals in (1). -/
private noncomputable def coef (s : ℝ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ ((s : ℂ) / 2 - 1) / Complex.Gamma ((s : ℂ) / 2)

private lemma coef_eq {s t : ℝ} (ht : 0 < t) :
    coef s t = ((t ^ (s / 2 - 1) / Real.Gamma (s / 2) : ℝ) : ℂ) := by
  rw [coef, Complex.ofReal_div, Complex.ofReal_cpow ht.le, ← Complex.Gamma_ofReal]
  push_cast
  rfl

private lemma norm_coef {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ‖coef s t‖ = t ^ (s / 2 - 1) / Real.Gamma (s / 2) := by
  have hG : 0 < Real.Gamma (s / 2) := Real.Gamma_pos_of_pos (by positivity)
  rw [coef_eq ht, Complex.norm_of_nonneg (div_nonneg (Real.rpow_nonneg ht.le _) hG.le)]

/-- The character `e^{2πi⟨x, η⟩}`. -/
private noncomputable def char (η x : Euc d) : ℂ :=
  Complex.exp (2 * π * Complex.I * (inner ℝ x η : ℝ))

private lemma norm_char (η x : Euc d) : ‖char η x‖ = 1 := by
  rw [char, Complex.norm_exp]
  simp

private lemma continuous_char (η : Euc d) : Continuous (char η) := by
  unfold char
  fun_prop

private lemma char_mul (η w x : Euc d) : char w x * char η x = char (w + η) x := by
  rw [char, char, char, ← Complex.exp_add, inner_add_right]
  push_cast
  ring_nf

/-- The integrand of the first integral in (1), as a function of `(x, t)`. -/
private noncomputable def heat (s : ℝ) (p : Euc d × ℝ) : ℂ :=
  (Real.exp (-(‖p.1‖ ^ 2 * p.2)) : ℂ) * coef s p.2

private lemma nearTerm_eq_integral_heat (s : ℝ) (x : Euc d) :
    nearTerm s ‖x‖ = ∫ t in Ioi (1 : ℝ), heat s (x, t) := rfl

private lemma measurable_heat (s : ℝ) : Measurable (heat (d := d) s) := by
  unfold heat coef
  fun_prop

/-- The Fourier transform of the Gaussian. -/
private lemma integral_gaussian_char {t : ℝ} (ht : 0 < t) (η : Euc d) :
    ∫ x : Euc d, (Real.exp (-(‖x‖ ^ 2 * t)) : ℂ) * char η x =
      (((π / t) ^ ((d : ℝ) / 2) * Real.exp (-(π ^ 2 * ‖η‖ ^ 2 / t)) : ℝ) : ℂ) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := Euc d) (b := (t : ℂ))
    (by simpa using ht) (2 * π * Complex.I) η
  have he : ∀ x : Euc d, (Real.exp (-(‖x‖ ^ 2 * t)) : ℂ) * char η x =
      Complex.exp (-(t : ℂ) * (‖x‖ : ℂ) ^ 2 + 2 * π * Complex.I * (inner ℝ η x : ℝ)) := by
    intro x
    rw [char, Complex.ofReal_exp, ← Complex.exp_add, real_inner_comm]
    push_cast
    ring_nf
  simp_rw [he]
  rw [h, finrank_euclideanSpace_fin, Complex.ofReal_mul,
    Complex.ofReal_cpow (by positivity), Complex.ofReal_exp]
  congr 1
  · push_cast
    rfl
  · congr 1
    push_cast
    rw [mul_pow, mul_pow, Complex.I_sq]
    field_simp
    ring

private lemma integrable_gaussian {t : ℝ} (ht : 0 < t) :
    Integrable fun x : Euc d ↦ Real.exp (-(‖x‖ ^ 2 * t)) := by
  refine Integrable.of_integral_ne_zero ?_
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Euc d) ht
  have he : (fun x : Euc d ↦ Real.exp (-(‖x‖ ^ 2 * t))) =
      fun x : Euc d ↦ Real.exp (-t * ‖x‖ ^ 2) := by
    funext x
    ring_nf
  rw [he, h]
  exact (Real.rpow_pos_of_pos (by positivity) _).ne'

private lemma integrable_heat {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    Integrable (heat (d := d) s) (volume.prod (volume.restrict (Ioi (1 : ℝ)))) := by
  refine (integrable_prod_iff' (measurable_heat s).aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
    change Integrable (fun x : Euc d ↦ (Real.exp (-(‖x‖ ^ 2 * t)) : ℂ) * coef s t) volume
    exact ((integrable_gaussian ht0).ofReal (𝕜 := ℂ)).mul_const _
  · have hint : IntegrableOn (fun t : ℝ ↦ (π / t) ^ ((d : ℝ) / 2) * t ^ (s / 2 - 1) /
        Real.Gamma (s / 2)) (Ioi 1) := by
      refine (Integrable.of_integral_ne_zero ?_).div_const _
      rw [integral_pi_div_rpow_mul_rpow hsd]
      have : (0 : ℝ) < d - s := by linarith
      positivity
    refine hint.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
    have hn : ∀ x : Euc d, ‖heat s (x, t)‖ =
        Real.exp (-t * ‖x‖ ^ 2) * (t ^ (s / 2 - 1) / Real.Gamma (s / 2)) := by
      intro x
      rw [heat, norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg _), norm_coef hs ht0]
      ring_nf
    simp_rw [hn]
    rw [integral_mul_const, GaussianFourier.integral_rexp_neg_mul_sq_norm ht0,
      finrank_euclideanSpace_fin, mul_div_assoc]

private lemma integrable_heat_char {s : ℝ} (hs : 0 < s) (hsd : s < d) (η : Euc d) :
    Integrable (fun p ↦ heat s p * char η p.1)
      (volume.prod (volume.restrict (Ioi (1 : ℝ)))) :=
  (integrable_heat hs hsd).mul_bdd (c := 1)
    ((continuous_char η).comp continuous_fst).aestronglyMeasurable
    (.of_forall fun p ↦ (norm_char η p.1).le)

private lemma integrable_nearTerm_norm {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    Integrable fun x : Euc d ↦ nearTerm s ‖x‖ :=
  (integrable_heat hs hsd).integral_prod_left

/-- The integrand in `t` of the Fourier coefficients of `F_{s,Λ}`. -/
private noncomputable def modeTerm (s : ℝ) (η : Euc d) (t : ℝ) : ℂ :=
  (((π / t) ^ ((d : ℝ) / 2) * Real.exp (-(π ^ 2 * ‖η‖ ^ 2 / t)) : ℝ) : ℂ) * coef s t

private lemma farTerm_eq_integral_modeTerm (s : ℝ) (η : Euc d) :
    farTerm d s ‖η‖ = ∫ t in Ioc (0 : ℝ) 1, modeTerm s η t := rfl

private lemma integral_nearTerm_mul_char {s : ℝ} (hs : 0 < s) (hsd : s < d) (η : Euc d) :
    ∫ x : Euc d, nearTerm s ‖x‖ * char η x = ∫ t in Ioi (1 : ℝ), modeTerm s η t := by
  have h1 : ∀ x : Euc d, nearTerm s ‖x‖ * char η x =
      ∫ t in Ioi (1 : ℝ), heat s (x, t) * char η x := fun x ↦ by
    rw [nearTerm_eq_integral_heat, integral_mul_const]
  simp_rw [h1]
  rw [integral_integral_swap (integrable_heat_char hs hsd η)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
  have h2 : ∀ x : Euc d, heat s (x, t) * char η x =
      (Real.exp (-(‖x‖ ^ 2 * t)) : ℂ) * char η x * coef s t := fun x ↦ by
    rw [heat]
    ring
  simp_rw [h2]
  rw [integral_mul_const, integral_gaussian_char ht0, modeTerm]

private lemma integrableOn_modeTerm_Ioi_one {s : ℝ} (hs : 0 < s) (hsd : s < d) (η : Euc d) :
    IntegrableOn (modeTerm s η) (Ioi (1 : ℝ)) := by
  refine (integrable_heat_char hs hsd η).integral_prod_right.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
  have h2 : ∀ x : Euc d, heat s (x, t) * char η x =
      (Real.exp (-(‖x‖ ^ 2 * t)) : ℂ) * char η x * coef s t := fun x ↦ by
    rw [heat]
    ring
  simp_rw [h2]
  rw [integral_mul_const, integral_gaussian_char ht0, modeTerm]

/-- The integral over `(0, ∞)` of the mode `η ≠ 0`. -/
private lemma integral_modeTerm {s : ℝ} (hsd : s < d) {η : Euc d} (hη : η ≠ 0) :
    IntegrableOn (modeTerm s η) (Ioi 0) ∧ ∫ t in Ioi (0 : ℝ), modeTerm s η t =
      ((fourierConst d s * (‖η‖ ^ (d - s))⁻¹ : ℝ) : ℂ) := by
  have hn : 0 < ‖η‖ := norm_pos_iff.2 hη
  have hc : 0 < π * ‖η‖ := mul_pos Real.pi_pos hn
  have hα : (s - d) / 2 - 1 < -1 := by linarith
  obtain ⟨hi, hv⟩ := integral_exp_neg_sq_div_mul_rpow hc hα
  have he : EqOn (modeTerm s η) (fun t ↦ ((π ^ ((d : ℝ) / 2) / Real.Gamma (s / 2) *
      (Real.exp (-((π * ‖η‖) ^ 2 / t)) * t ^ ((s - d) / 2 - 1)) : ℝ) : ℂ)) (Ioi 0) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have h : t ^ ((s - d) / 2 - 1) = t ^ (s / 2 - 1) / t ^ ((d : ℝ) / 2) := by
      rw [← Real.rpow_sub ht0]
      ring_nf
    simp only [modeTerm, coef_eq ht0]
    rw [← Complex.ofReal_mul, h, Real.div_rpow Real.pi_pos.le ht0.le, mul_pow]
    congr 1
    ring
  refine ⟨IntegrableOn.congr_fun (hi.const_mul _).ofReal he.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_complex_ofReal, integral_const_mul, hv]
  congr 1
  have h1 : (π * ‖η‖) ^ (2 * ((s - d) / 2 - 1) + 2) =
      π ^ (s - d) * (‖η‖ ^ (d - s))⁻¹ := by
    rw [show 2 * ((s - d) / 2 - 1) + 2 = s - d by ring, Real.mul_rpow Real.pi_pos.le hn.le,
      ← Real.rpow_neg hn.le, neg_sub]
  have h2 : π ^ (s - (d : ℝ) / 2) = π ^ ((d : ℝ) / 2) * π ^ (s - d) := by
    rw [← Real.rpow_add Real.pi_pos]
    ring_nf
  rw [h1, show -((s - d) / 2 - 1) - 1 = (d - s) / 2 by ring, fourierConst, h2]
  ring

variable (b : Basis (Fin d) ℝ (Euc d)) {s : ℝ}

/-- The first sum in (1). -/
private noncomputable def nearSum (s : ℝ) (u : Euc d) : ℂ :=
  ∑' v : latticeOf b, nearTerm s ‖u + v‖

/-- The second sum in (1). -/
private noncomputable def farSum (s : ℝ) (u : Euc d) : ℂ :=
  ∑' w : {w : dualLattice (latticeOf b) // w ≠ 0},
    char (w : Euc d) u * farTerm d s ‖(w : Euc d)‖

private lemma periodicRiesz_eq (u : Euc d) :
    periodicRiesz (latticeOf b) s u = nearSum b s u +
      ((ZLattice.covolume (latticeOf b) : ℝ) : ℂ)⁻¹ * farSum b s u := rfl

private lemma summable_norm_farSum (s : ℝ) (u : Euc d) :
    Summable fun w : {w : dualLattice (latticeOf b) // w ≠ 0} ↦
      ‖char (w : Euc d) u * farTerm d s ‖(w : Euc d)‖‖ := by
  simpa only [norm_mul, norm_char, one_mul] using
    summable_norm_farTerm (latticeOf b) (s : ℂ)

private lemma continuous_farSum (s : ℝ) : Continuous (farSum b s) := by
  refine continuous_tsum (fun w ↦ (continuous_char _).mul continuous_const)
    (summable_norm_farTerm (latticeOf b) (s : ℂ)) fun w u ↦ ?_
  rw [norm_mul, norm_char, one_mul]

private lemma integrable_farSum (s : ℝ) : Integrable (farSum b s) (torusMeasure b) := by
  refine .of_bound (continuous_farSum b s).aestronglyMeasurable
    (∑' w : {w : dualLattice (latticeOf b) // w ≠ 0}, ‖farTerm d s ‖(w : Euc d)‖‖)
    (.of_forall fun u ↦ ?_)
  refine (norm_tsum_le_tsum_norm (summable_norm_farSum b s u)).trans_eq (tsum_congr fun w ↦ ?_)
  rw [norm_mul, norm_char, one_mul]

private lemma integrable_nearSum (hs : 0 < s) (hsd : s < d) :
    Integrable (nearSum b s) (torusMeasure b) := by
  have hmeas : Measurable (nearSum b s) := by
    have h : nearSum b s = fun u ↦ periodicRiesz (latticeOf b) s u -
        ((ZLattice.covolume (latticeOf b) : ℝ) : ℂ)⁻¹ * farSum b s u := by
      funext u
      rw [periodicRiesz_eq, add_sub_cancel_right]
    rw [h]
    exact (measurable_periodicRiesz _).sub ((continuous_farSum b s).measurable.const_mul _)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have hg := integrable_nearTerm_norm (d := d) hs hsd
  have hm : ∀ v : latticeOf b,
      AEMeasurable (fun u : Euc d ↦ ‖nearTerm s ‖u + v‖‖ₑ)
        (volume.restrict (ZSpan.fundamentalDomain b)) := fun v ↦
    (hg.comp_add_right (v : Euc d)).aestronglyMeasurable.eNorm.restrict
  have hfin : ∫⁻ u in ZSpan.fundamentalDomain b, ‖nearSum b s u‖ₑ < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun u ↦ eNorm_tsum_le_tsum_eNorm) ?_
    rw [lintegral_tsum hm]
    have h := (ZSpan.isAddFundamentalDomain b volume).lintegral_eq_tsum''
      (fun x : Euc d ↦ ‖nearTerm s ‖x‖‖ₑ)
    have h' : ∑' v : latticeOf b, ∫⁻ u in ZSpan.fundamentalDomain b, ‖nearTerm s ‖u + v‖‖ₑ =
        ∫⁻ x : Euc d, ‖nearTerm s ‖x‖‖ₑ := by
      rw [h]
      refine tsum_congr fun v ↦ lintegral_congr fun u ↦ ?_
      rw [add_comm]
      rfl
    rw [h']
    exact hg.hasFiniteIntegral
  have h0 := ZSpan.measure_fundamentalDomain_ne_zero b (μ := volume)
  rw [HasFiniteIntegral, torusMeasure, lintegral_smul_measure]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 h0)) hfin

private lemma integral_nearSum_mul_char (hs : 0 < s) (hsd : s < d) {η : Euc d}
    (hη : η ∈ dualLattice (latticeOf b)) :
    ∫ u, nearSum b s u * char η u ∂torusMeasure b =
      ((ZLattice.covolume (latticeOf b) : ℝ) : ℂ)⁻¹ *
        ∫ t in Ioi (1 : ℝ), modeTerm s η t := by
  have hf : Integrable fun x : Euc d ↦ nearTerm s ‖x‖ * char η x :=
    (integrable_nearTerm_norm hs hsd).mul_bdd (c := 1)
      (continuous_char η).aestronglyMeasurable (.of_forall fun x ↦ (norm_char η x).le)
  rw [← integral_nearTerm_mul_char hs hsd η, ← integral_tsum_torusMeasure b hf]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  have hper : ∀ v : latticeOf b, char η (u + v) = char η u := by
    intro v
    obtain ⟨n, hn⟩ := hη v v.property
    rw [char, char, inner_add_left, real_inner_comm η (v : Euc d), hn, Complex.ofReal_add,
      mul_add, Complex.exp_add, Complex.ofReal_intCast, mul_comm _ (n : ℂ),
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [nearSum, hper, tsum_mul_right]

private lemma integral_farSum_mul_char {η : Euc d} (hη : η ∈ dualLattice (latticeOf b)) :
    ∫ u, farSum b s u * char η u ∂torusMeasure b =
      if η = 0 then 0 else farTerm d s ‖η‖ := by
  set F : {w : dualLattice (latticeOf b) // w ≠ 0} → Euc d → ℂ :=
    fun w u ↦ char ((w : Euc d) + η) u * farTerm d s ‖(w : Euc d)‖ with hF
  have hint : ∀ w, Integrable (F w) (torusMeasure b) := fun w ↦ by
    refine .of_bound ((continuous_char _).mul continuous_const).aestronglyMeasurable
      ‖farTerm d s ‖(w : Euc d)‖‖ (.of_forall fun u ↦ ?_)
    rw [hF, norm_mul, norm_char, one_mul]
  have hsum : Summable fun w ↦ ∫ u, ‖F w u‖ ∂torusMeasure b := by
    refine (summable_norm_farTerm (latticeOf b) (s : ℂ)).congr fun w ↦ ?_
    simp [hF, norm_char]
  have h1 : ∀ u, farSum b s u * char η u = ∑' w, F w u := fun u ↦ by
    rw [farSum, ← tsum_mul_right]
    refine tsum_congr fun w ↦ ?_
    rw [hF]
    simp only [← char_mul]
    ring
  have h2 : ∀ w, ∫ u, F w u ∂torusMeasure b =
      if ((w : dualLattice (latticeOf b)) : Euc d) + η = 0
        then farTerm d s ‖(w : Euc d)‖ else 0 := fun w ↦ by
    have h := integral_exp_torusMeasure b (add_mem (w : dualLattice (latticeOf b)).property hη)
    simp only [hF, integral_mul_const, char]
    rw [h, ite_mul, one_mul, zero_mul]
  simp_rw [h1]
  rw [← integral_tsum_of_summable_integral_norm hint hsum, tsum_congr h2]
  split_ifs with h0
  · refine (tsum_congr fun w ↦ ite_eq_right ?_).trans tsum_zero
    rw [h0, add_zero]
    exact fun h ↦ w.property (Subtype.ext h)
  · have hne : (⟨-η, neg_mem hη⟩ : dualLattice (latticeOf b)) ≠ 0 := fun h ↦
      h0 (neg_eq_zero.1 (congrArg Subtype.val h))
    rw [tsum_eq_single ⟨⟨-η, neg_mem hη⟩, hne⟩]
    · simp
    · intro w hw
      refine ite_eq_right fun h ↦ hw ?_
      exact Subtype.ext (Subtype.ext (eq_neg_of_add_eq_zero_left h))

/-- The Fourier coefficient of `F_{s,Λ}` at `η`, split into the two sums of (1). -/
private lemma integral_periodicRiesz_mul_char (hs : 0 < s) (hsd : s < d) {η : Euc d}
    (hη : η ∈ dualLattice (latticeOf b)) :
    ∫ u, periodicRiesz (latticeOf b) s u * char η u ∂torusMeasure b =
      ((ZLattice.covolume (latticeOf b) : ℝ) : ℂ)⁻¹ *
        ((∫ t in Ioi (1 : ℝ), modeTerm s η t) + if η = 0 then 0 else farTerm d s ‖η‖) := by
  have hb : ∀ {f : Euc d → ℂ}, Integrable f (torusMeasure b) →
      Integrable (fun u ↦ f u * char η u) (torusMeasure b) := fun hf ↦
    hf.mul_bdd (c := 1) (continuous_char η).aestronglyMeasurable
      (.of_forall fun x ↦ (norm_char η x).le)
  have h : ∀ u, periodicRiesz (latticeOf b) s u * char η u = nearSum b s u * char η u +
      ((ZLattice.covolume (latticeOf b) : ℝ) : ℂ)⁻¹ * (farSum b s u * char η u) := fun u ↦ by
    rw [periodicRiesz_eq]
    ring
  simp_rw [h]
  rw [integral_add (hb (integrable_nearSum b hs hsd))
      ((hb (integrable_farSum b s)).const_mul _), integral_const_mul,
    integral_nearSum_mul_char b hs hsd hη, integral_farSum_mul_char b hη, mul_add]

/-- `F_{s,Λ}` is integrable on the torus for `0 < s < d`. -/
theorem integrable_periodicRiesz (hs : 0 < s) (hsd : s < d) :
    Integrable (periodicRiesz (latticeOf b) s) (torusMeasure b) := by
  exact (integrable_nearSum b hs hsd).add ((integrable_farSum b s).const_mul _)

/-- `∫_Ω F_{s,Λ} dμ = 2π^{d/2} |Λ|⁻¹ / (Γ(s/2) (d - s))`. -/
theorem integral_periodicRiesz (hs : 0 < s) (hsd : s < d) :
    ∫ u, periodicRiesz (latticeOf b) s u ∂torusMeasure b = meanConst (latticeOf b) s := by
  have h := integral_periodicRiesz_mul_char b hs hsd (zero_mem (dualLattice (latticeOf b)))
  have h1 : ∀ u : Euc d, char 0 u = 1 := fun u ↦ by simp [char]
  simp only [h1, mul_one, ite_true, add_zero] at h
  have h2 : EqOn (modeTerm s (0 : Euc d)) (fun t ↦ (((π / t) ^ ((d : ℝ) / 2) * t ^ (s / 2 - 1) /
      Real.Gamma (s / 2) : ℝ) : ℂ)) (Ioi 1) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
    simp only [modeTerm, coef_eq ht0]
    rw [← Complex.ofReal_mul, norm_zero]
    congr 1
    rw [zero_pow two_ne_zero, mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one, mul_div_assoc]
  rw [h, setIntegral_congr_fun measurableSet_Ioi h2, integral_complex_ofReal, integral_div,
    integral_pi_div_rpow_mul_rpow hsd, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 1
  have h1 : (d : ℝ) - s ≠ 0 := by linarith
  have h2 : Real.Gamma (s / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h3 : ZLattice.covolume (latticeOf b) ≠ 0 := (ZLattice.covolume_pos _ _).ne'
  rw [meanConst]
  field_simp

/-- `∫_{Ω²} F_{s,Λ}(u - v) dμ(u) dμ(v) = 2π^{d/2} |Λ|⁻¹ / (Γ(s/2) (d - s))`. -/
theorem integral_integral_periodicRiesz_sub (hs : 0 < s) (hsd : s < d) :
    ∫ u, ∫ v, periodicRiesz (latticeOf b) s (u - v) ∂torusMeasure b ∂torusMeasure b =
      meanConst (latticeOf b) s := by
  have h : ∀ u, ∫ v, periodicRiesz (latticeOf b) s (u - v) ∂torusMeasure b =
      meanConst (latticeOf b) s := fun u ↦ by
    have h1 : ∀ v, periodicRiesz (latticeOf b) s (u - v) =
        periodicRiesz (latticeOf b) s (v + -u) := fun v ↦ by
      rw [← periodicRiesz_neg, neg_sub, sub_eq_add_neg]
    simp_rw [h1]
    rw [integral_torusMeasure_add_right b
      (fun v hv x ↦ periodicRiesz_add_mem (s : ℂ) x hv), integral_periodicRiesz b hs hsd]
  simp [h]

/-- For `η ∈ Λ^* \ {0}`, `∫_Ω F_{s,Λ}(u) e^{2πi⟨u, η⟩} dμ(u) = π^{s-d/2} Γ((d-s)/2) / (Γ(s/2) |Λ|)
|η|^{s-d}`. -/
theorem integral_periodicRiesz_mul_exp (hs : 0 < s) (hsd : s < d) {η : Euc d}
    (hη : η ∈ dualLattice (latticeOf b)) (hη0 : η ≠ 0) :
    ∫ u, periodicRiesz (latticeOf b) s u * Complex.exp (2 * π * Complex.I * (inner ℝ u η : ℝ))
        ∂torusMeasure b =
      ((fourierConst d s * (ZLattice.covolume (latticeOf b))⁻¹ * (‖η‖ ^ (d - s))⁻¹ : ℝ) : ℂ) := by
  obtain ⟨hi, hv⟩ := integral_modeTerm hsd hη0
  have h := integral_periodicRiesz_mul_char b hs hsd hη
  rw [ite_eq_right hη0, farTerm_eq_integral_modeTerm, add_comm (∫ t in Ioi (1 : ℝ), modeTerm s η t),
    ← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hi.mono_set Ioc_subset_Ioi_self) (integrableOn_modeTerm_Ioi_one hs hsd η),
    Ioc_union_Ioi_eq_Ioi zero_le_one, hv, ← Complex.ofReal_inv, ← Complex.ofReal_mul] at h
  refine h.trans ?_
  congr 1
  ring

end PeriodicRiesz
