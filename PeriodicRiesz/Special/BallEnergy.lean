/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Special.BesselIntegral
public import PeriodicRiesz.Energy.RiemannSum
public import PeriodicRiesz.Rearrangement.Riesz
public import TauCeti.Analysis.SpecialFunctions.Bessel.Zonal.Fourier

/-!
# The energy of a ball

The first part of Proposition 3 of J. Marzo, J. Ortega-Cerdà, *Expected Riesz energy of some
determinantal processes on flat tori*, Constr. Approx. 47 (2018), 75–88: the energy of a bounded
set in terms of the Fourier transform of its indicator (`integral_norm_sub_rpow_eq_fourier`), the
Fourier transform of the indicator of a ball (`fourier_indicator_ball`), and the energy of a ball
with Bessel functions (`proposition3`).

## Implementation notes

The paper states the identity between the energy of a set and the Fourier transform of its
indicator "in distributional sense". Here it is proved with Gaussians: `|x|^{-s}` is an integral of
`e^{-t|x|²}`, each Gaussian is the Fourier transform of a Gaussian, and Tonelli gives the identity
for Lebesgue integrals of nonnegative functions, which also gives the integrability.

Proposition 3 needs the range `0 < s < d`, see item 1.14 of `NOTEBOOK.md`.
-/

public section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal Real FourierTransform

namespace PeriodicRiesz

variable {d : ℕ}

/-- The area `ω_{d-1}` of the unit sphere of `ℝ^d` is positive for `d > 0`. -/
theorem sphereArea_pos (hd : 0 < d) : 0 < sphereArea d := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < (d : ℝ) / 2 + 1 by positivity)
  have := Real.pi_pos
  unfold sphereArea
  positivity

/-- The constant in the Fourier transform of `|x|^{-s}` is positive for `0 < s < d`. -/
theorem fourierConst_pos {s : ℝ} (hs : 0 < s) (hsd : s < d) : 0 < fourierConst d s := by
  have := Real.Gamma_pos_of_pos (half_pos (sub_pos.2 hsd))
  have := Real.Gamma_pos_of_pos (half_pos hs)
  have := Real.pi_pos
  unfold fourierConst
  positivity

/-- The energy for the measure `ν = |Λ| dx` is `|Λ|²` times the energy for the Lebesgue measure. -/
theorem contEnergy_dualMeasure (Λ : Submodule ℤ (Euc d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (D : Set (Euc d)) (t : ℝ) :
    contEnergy (dualMeasure Λ) D t =
      ZLattice.covolume Λ ^ 2 * ∫ x in D, ∫ y in D, ‖x - y‖ ^ (-t) := by
  simp only [contEnergy, dualMeasure, Measure.restrict_smul, integral_smul_measure, smul_eq_mul,
    integral_const_mul, ENNReal.toReal_ofReal (ZLattice.covolume_pos Λ).le]
  ring

/-- `∫_0^∞ e^{-r² t} t^{s/2-1} / Γ(s/2) dt = r^{-s}` for `r > 0`, as a Lebesgue integral. -/
private theorem lintegral_exp_neg_mul_rpow_div_Gamma {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(t * r ^ 2)) * (t ^ (s / 2 - 1) / Real.Gamma (s / 2))) =
      ENNReal.ofReal (r ^ (-s)) := by
  have hΓ : 0 < Real.Gamma (s / 2) := Real.Gamma_pos_of_pos (half_pos hs)
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (half_pos hs) (pow_pos hr 2)
  have hv : (1 / r ^ 2) ^ (s / 2) = r ^ (-s) := by
    rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hr.le,
      Real.rpow_neg hr.le]
    congr 2
    push_cast
    ring
  have hi : IntegrableOn (fun t : ℝ ↦ t ^ (s / 2 - 1) * Real.exp (-(r ^ 2 * t))) (Ioi 0) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [h]
    have : 0 < 1 / r ^ 2 := by positivity
    positivity
  have heq : ∀ t : ℝ, Real.exp (-(t * r ^ 2)) * (t ^ (s / 2 - 1) / Real.Gamma (s / 2)) =
      t ^ (s / 2 - 1) * Real.exp (-(r ^ 2 * t)) / Real.Gamma (s / 2) := by
    intro t
    rw [mul_comm t]
    ring
  simp_rw [heq]
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const _), integral_div, h, hv,
    mul_div_cancel_right₀ _ hΓ.ne']
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  exact div_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le) hΓ.le

/-- The same integral against the Gaussian `(π/t)^{d/2} e^{-π² r² / t}`. -/
private theorem lintegral_gaussian_mul_rpow_div_Gamma {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hsd : s < d) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal
        ((π / t) ^ ((d : ℝ) / 2) * Real.exp (-(π ^ 2 * r ^ 2 / t)) *
          (t ^ (s / 2 - 1) / Real.Gamma (s / 2))) =
      ENNReal.ofReal (fourierConst d s / r ^ ((d : ℝ) - s)) := by
  have hΓ : 0 < Real.Gamma (s / 2) := Real.Gamma_pos_of_pos (half_pos hs)
  have hπ := Real.pi_pos
  have hα : s / 2 - 1 - (d : ℝ) / 2 < -1 := by linarith
  obtain ⟨hi, hv⟩ := integral_exp_neg_sq_div_mul_rpow (mul_pos hπ hr) hα
  set C : ℝ := π ^ ((d : ℝ) / 2) / Real.Gamma (s / 2) with hC
  have hC0 : 0 ≤ C := div_nonneg (Real.rpow_nonneg hπ.le _) hΓ.le
  have heq : EqOn (fun t : ℝ ↦ (π / t) ^ ((d : ℝ) / 2) * Real.exp (-(π ^ 2 * r ^ 2 / t)) *
        (t ^ (s / 2 - 1) / Real.Gamma (s / 2)))
      (fun t ↦ C * (Real.exp (-((π * r) ^ 2 / t)) * t ^ (s / 2 - 1 - (d : ℝ) / 2)))
      (Ioi 0) := by
    intro t (ht : 0 < t)
    simp only [hC, Real.div_rpow hπ.le ht.le, mul_pow, Real.rpow_sub ht (s / 2 - 1)]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ congrArg ENNReal.ofReal (heq ht)),
    ← ofReal_integral_eq_lintegral_ofReal (hi.const_mul C), integral_const_mul, hv]
  · congr 1
    have e1 : 2 * (s / 2 - 1 - (d : ℝ) / 2) + 2 = -((d : ℝ) - s) := by ring
    have e2 : -(s / 2 - 1 - (d : ℝ) / 2) - 1 = ((d : ℝ) - s) / 2 := by ring
    have e3 : π ^ (s - (d : ℝ) / 2) = π ^ ((d : ℝ) / 2) * π ^ (-((d : ℝ) - s)) := by
      rw [← Real.rpow_add hπ]
      ring_nf
    rw [e1, e2, Real.mul_rpow hπ.le hr.le, fourierConst, e3, Real.rpow_neg hr.le, hC]
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact mul_nonneg hC0 (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _))

/-- The Gaussian `e^{-t |w|²}` is the Fourier integral of `(π/t)^{d/2} e^{-π² |ξ|² / t}`. -/
private theorem integral_gaussian_mul_char {t : ℝ} (ht : 0 < t) (w : Euc d) :
    ∫ ξ : Euc d, (((π / t) ^ ((d : ℝ) / 2) * Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / t)) : ℝ) : ℂ) *
        (𝐞 (-(inner ℝ ξ w)) : ℂ) = (Real.exp (-(t * ‖w‖ ^ 2)) : ℂ) := by
  have hπ := Real.pi_pos
  have hb : 0 < (((π ^ 2 / t : ℝ)) : ℂ).re := by
    rw [Complex.ofReal_re]
    positivity
  have h := fourier_gaussian_innerProductSpace (V := Euc d) hb w
  rw [Real.fourier_eq] at h
  have h1 : ∀ ξ : Euc d, (((π / t) ^ ((d : ℝ) / 2) *
        Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / t)) : ℝ) : ℂ) * (𝐞 (-(inner ℝ ξ w)) : ℂ) =
      (((π / t) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
        (𝐞 (-(inner ℝ ξ w)) • Complex.exp (-((π ^ 2 / t : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2)) := by
    intro ξ
    rw [Circle.smul_def, smul_eq_mul]
    push_cast
    rw [show -((π : ℂ) ^ 2 / t) * (‖ξ‖ : ℂ) ^ 2 = -((π : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / t) by ring]
    ring
  simp_rw [h1]
  rw [integral_const_mul, h, finrank_euclideanSpace_fin]
  have h2 : (π : ℂ) / ((π ^ 2 / t : ℝ) : ℂ) = ((t / π : ℝ) : ℂ) := by
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hπ.ne'
    push_cast
    field_simp
  have h3 : -(π : ℂ) ^ 2 * (‖w‖ : ℂ) ^ 2 / ((π ^ 2 / t : ℝ) : ℂ) =
      ((-(t * ‖w‖ ^ 2) : ℝ) : ℂ) := by
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hπ.ne'
    have : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
    push_cast
    field_simp
  rw [h2, h3, show ((d : ℕ) : ℂ) / 2 = (((d : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_exp, ← mul_assoc,
    ← Complex.ofReal_mul, ← Real.mul_rpow (by positivity) (by positivity)]
  rw [show π / t * (t / π) = 1 by field_simp, Real.one_rpow, Complex.ofReal_one, one_mul]

/-- The Gaussian `(π/t)^{d/2} e^{-π² |ξ|² / t}` is integrable. -/
private theorem integrable_gaussian {t : ℝ} (ht : 0 < t) :
    Integrable fun ξ : Euc d ↦ (π / t) ^ ((d : ℝ) / 2) * Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / t)) := by
  have hb : 0 < (((π ^ 2 / t : ℝ)) : ℂ).re := by
    rw [Complex.ofReal_re]
    have := Real.pi_pos
    positivity
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Euc d) hb 0 0).norm
  refine (h.congr (Eventually.of_forall fun ξ ↦ ?_)).const_mul _
  simp only [zero_mul, add_zero]
  rw [show -((π ^ 2 / t : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2 = ((-(π ^ 2 * ‖ξ‖ ^ 2 / t) : ℝ) : ℂ) by
    push_cast; ring, ← Complex.ofReal_exp, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- The Gaussian energy of `K` in terms of the Fourier transform of its indicator. -/
private theorem lintegral_exp_neg_sq_eq_fourier {K : Set (Euc d)} (hK : MeasurableSet K)
    (hKb : Bornology.IsBounded K) {t : ℝ} (ht : 0 < t) :
    ∫⁻ p in K ×ˢ K, ENNReal.ofReal (Real.exp (-(t * ‖p.1 - p.2‖ ^ 2))) ∂volume.prod volume =
      ∫⁻ ξ : Euc d, ENNReal.ofReal ((π / t) ^ ((d : ℝ) / 2) *
        Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / t)) * ‖𝓕 (K.indicator (1 : Euc d → ℂ)) ξ‖ ^ 2) := by
  set g : Euc d → ℝ := fun ξ ↦ (π / t) ^ ((d : ℝ) / 2) * Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / t))
    with hg
  have hg0 : ∀ ξ, 0 ≤ g ξ := fun ξ ↦ by
    have := Real.pi_pos
    positivity
  have hgi : Integrable g := integrable_gaussian ht
  have hKfin : volume K < ⊤ := hKb.measure_lt_top
  have : IsFiniteMeasure ((volume.prod volume).restrict (K ×ˢ K) : Measure (Euc d × Euc d)) := by
    refine isFiniteMeasure_restrict.2 ?_
    rw [Measure.prod_prod]
    exact (ENNReal.mul_lt_top hKfin hKfin).ne
  -- the square of the modulus of the Fourier transform as a double integral
  have hF : ∀ ξ : Euc d, ((‖𝓕 (K.indicator (1 : Euc d → ℂ)) ξ‖ ^ 2 : ℝ) : ℂ) =
      ∫ p in K ×ˢ K, (𝐞 (-(inner ℝ ξ (p.1 - p.2))) : ℂ) ∂volume.prod volume := by
    intro ξ
    have h1 : 𝓕 (K.indicator (1 : Euc d → ℂ)) ξ = ∫ x in K, (𝐞 (-(inner ℝ x ξ)) : ℂ) := by
      rw [Real.fourier_eq, ← integral_indicator hK]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ K <;> simp [hx, Circle.smul_def]
    have h2 : (starRingEnd ℂ) (𝓕 (K.indicator (1 : Euc d → ℂ)) ξ) =
        ∫ x in K, (𝐞 (inner ℝ x ξ) : ℂ) := by
      rw [h1, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, neg_neg]
    rw [Complex.ofReal_pow, ← Complex.mul_conj', h2, h1, ← setIntegral_prod_mul]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
    congr 3
    rw [inner_sub_right, real_inner_comm p.1, real_inner_comm p.2]
    ring
  have hcont : Continuous fun q : Euc d × (Euc d × Euc d) ↦
      (g q.1 : ℂ) * (𝐞 (-(inner ℝ q.1 (q.2.1 - q.2.2))) : ℂ) := by
    refine (Complex.continuous_ofReal.comp ?_).mul
      (continuous_subtypeVal.comp (Real.continuous_fourierChar.comp (by fun_prop)))
    simp only [hg]
    fun_prop
  have hint : Integrable (Function.uncurry fun (ξ : Euc d) (p : Euc d × Euc d) ↦
      (g ξ : ℂ) * (𝐞 (-(inner ℝ ξ (p.1 - p.2))) : ℂ))
      (volume.prod ((volume.prod volume).restrict (K ×ˢ K))) := by
    refine (hgi.comp_fst _).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun q ↦ ?_)
    simp only [Function.uncurry, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hg0 _), le_refl]
  have hswap := integral_integral_swap hint
  have hL : (∫ ξ : Euc d, ∫ p in K ×ˢ K,
        (g ξ : ℂ) * (𝐞 (-(inner ℝ ξ (p.1 - p.2))) : ℂ) ∂volume.prod volume) =
      ((∫ ξ : Euc d, g ξ * ‖𝓕 (K.indicator (1 : Euc d → ℂ)) ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [integral_const_mul, ← hF, ← Complex.ofReal_mul]
  have hR : (∫ p in K ×ˢ K, (∫ ξ : Euc d,
        (g ξ : ℂ) * (𝐞 (-(inner ℝ ξ (p.1 - p.2))) : ℂ)) ∂volume.prod volume) =
      ((∫ p in K ×ˢ K, Real.exp (-(t * ‖p.1 - p.2‖ ^ 2)) ∂volume.prod volume : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall fun p ↦ integral_gaussian_mul_char ht _)
  have hreal := Complex.ofReal_injective (hL.symm.trans (hswap.trans hR))
  have hei : Integrable (fun p : Euc d × Euc d ↦ Real.exp (-(t * ‖p.1 - p.2‖ ^ 2)))
      ((volume.prod volume).restrict (K ×ˢ K)) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
    positivity
  have hFi : Integrable (fun ξ : Euc d ↦ g ξ * ‖𝓕 (K.indicator (1 : Euc d → ℂ)) ξ‖ ^ 2) := by
    have h := hint.integral_prod_left.re
    refine h.congr (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [Function.uncurry]
    rw [integral_const_mul, ← hF, ← Complex.ofReal_mul]
    exact Complex.ofReal_re _
  rw [← ofReal_integral_eq_lintegral_ofReal hei (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
    ← ofReal_integral_eq_lintegral_ofReal hFi
      (Eventually.of_forall fun ξ ↦ mul_nonneg (hg0 ξ) (sq_nonneg _)), hreal]

/-- The Fourier transform of the indicator of a bounded measurable set is measurable. -/
private theorem measurable_fourier_indicator {K : Set (Euc d)} (hK : MeasurableSet K)
    (hKb : Bornology.IsBounded K) : Measurable (𝓕 (K.indicator (1 : Euc d → ℂ))) := by
  have hi : Integrable (K.indicator (1 : Euc d → ℂ)) :=
    (integrable_indicator_iff hK).2 (integrableOn_const hKb.measure_lt_top.ne)
  exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by exact continuous_inner) hi).measurable

/-- The identity between the energy of `K` and the Fourier transform of its indicator, for
Lebesgue integrals: `|x - y|^{-s}` is an integral of Gaussians, and Tonelli. -/
private theorem lintegral_norm_sub_rpow_eq_fourier {K : Set (Euc d)} (hK : MeasurableSet K)
    (hKb : Bornology.IsBounded K) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∫⁻ p in K ×ˢ K, ENNReal.ofReal (‖p.1 - p.2‖ ^ (-s)) ∂volume.prod volume =
      ∫⁻ ξ : Euc d, ENNReal.ofReal (fourierConst d s *
        (‖𝓕 (K.indicator (1 : Euc d → ℂ)) ξ‖ ^ 2 / ‖ξ‖ ^ ((d : ℝ) - s))) := by
  have hd : 0 < d := by exact_mod_cast hs.trans hsd
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hΓ : 0 < Real.Gamma (s / 2) := Real.Gamma_pos_of_pos (half_pos hs)
  set F : Euc d → ℂ := 𝓕 (K.indicator (1 : Euc d → ℂ))
  have hFm : Measurable F := measurable_fourier_indicator hK hKb
  set w : ℝ → ℝ := fun t ↦ t ^ (s / 2 - 1) / Real.Gamma (s / 2) with hw
  have hw0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ w t := fun t (ht : 0 < t) ↦
    div_nonneg (Real.rpow_nonneg ht.le _) hΓ.le
  set S : Measure (Euc d × Euc d) := (volume.prod volume).restrict (K ×ˢ K) with hS
  -- the diagonal is a null set
  have hdiag : ∀ᵐ p : Euc d × Euc d ∂S, p.1 ≠ p.2 := by
    refine ae_restrict_of_ae ?_
    rw [Measure.ae_prod_iff_ae_ae]
    · refine Eventually.of_forall fun x ↦ ?_
      filter_upwards [Measure.ae_ne volume x] with y hy
      exact hy.symm
    · exact (isClosed_eq continuous_fst continuous_snd).measurableSet.compl
  have h1 : ∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ (-s)) ∂S =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ p,
        ENNReal.ofReal (Real.exp (-(t * ‖p.1 - p.2‖ ^ 2)) * w t) ∂S := by
    rw [lintegral_lintegral_swap]
    · refine lintegral_congr_ae ?_
      filter_upwards [hdiag] with p hp
      exact (lintegral_exp_neg_mul_rpow_div_Gamma (norm_pos_iff.2 (sub_ne_zero.2 hp)) hs).symm
    · refine Measurable.aemeasurable ?_
      simp only [hw]
      fun_prop
  have h2 : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ p,
        ENNReal.ofReal (Real.exp (-(t * ‖p.1 - p.2‖ ^ 2)) * w t) ∂S =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ ξ : Euc d, ENNReal.ofReal ((π / t) ^ ((d : ℝ) / 2) *
        Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / t)) * w t * ‖F ξ‖ ^ 2) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hm1 : Measurable fun p : Euc d × Euc d ↦
        ENNReal.ofReal (Real.exp (-(t * ‖p.1 - p.2‖ ^ 2))) := by fun_prop
    have hm2 : Measurable fun ξ : Euc d ↦ ENNReal.ofReal ((π / t) ^ ((d : ℝ) / 2) *
        Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / t)) * ‖F ξ‖ ^ 2) := by fun_prop
    have e1 : ∀ p : Euc d × Euc d,
        ENNReal.ofReal (Real.exp (-(t * ‖p.1 - p.2‖ ^ 2)) * w t) =
          ENNReal.ofReal (Real.exp (-(t * ‖p.1 - p.2‖ ^ 2))) * ENNReal.ofReal (w t) :=
      fun p ↦ ENNReal.ofReal_mul (Real.exp_pos _).le
    have e2 : ∀ ξ : Euc d, ENNReal.ofReal ((π / t) ^ ((d : ℝ) / 2) *
          Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / t)) * w t * ‖F ξ‖ ^ 2) =
        ENNReal.ofReal ((π / t) ^ ((d : ℝ) / 2) * Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / t)) *
          ‖F ξ‖ ^ 2) * ENNReal.ofReal (w t) := by
      intro ξ
      rw [← ENNReal.ofReal_mul' (hw0 t ht)]
      ring_nf
    simp_rw [e1, e2]
    rw [lintegral_mul_const _ hm1, lintegral_mul_const _ hm2, hS,
      lintegral_exp_neg_sq_eq_fourier hK hKb ht]
  have h3 : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ ξ : Euc d, ENNReal.ofReal ((π / t) ^ ((d : ℝ) / 2) *
        Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / t)) * w t * ‖F ξ‖ ^ 2) =
      ∫⁻ ξ : Euc d, ENNReal.ofReal (fourierConst d s * (‖F ξ‖ ^ 2 / ‖ξ‖ ^ ((d : ℝ) - s))) := by
    rw [lintegral_lintegral_swap]
    · refine lintegral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume (0 : Euc d)] with ξ hξ
      have e : ∀ t : ℝ, ENNReal.ofReal ((π / t) ^ ((d : ℝ) / 2) *
            Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / t)) * w t * ‖F ξ‖ ^ 2) =
          ENNReal.ofReal ((π / t) ^ ((d : ℝ) / 2) *
            Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / t)) * w t) * ENNReal.ofReal (‖F ξ‖ ^ 2) :=
        fun t ↦ ENNReal.ofReal_mul' (sq_nonneg _)
      simp_rw [e]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      simp only [hw]
      rw [lintegral_gaussian_mul_rpow_div_Gamma (norm_pos_iff.2 hξ) hs hsd,
        ← ENNReal.ofReal_mul' (sq_nonneg _)]
      congr 1
      ring
    · refine Measurable.aemeasurable ?_
      simp only [hw]
      fun_prop
  rw [h1, h2, h3]

/-- `π^{s-d/2} Γ((d-s)/2) / Γ(s/2) ∫ |𝓕 𝟙_K(ξ)|² |ξ|^{s-d} dξ = ∫_{K × K} |x - y|^{-s} dx dy` for a
bounded measurable `K` and `0 < s < d`. -/
theorem integral_norm_sub_rpow_eq_fourier {K : Set (Euc d)} (hK : MeasurableSet K)
    (hKb : Bornology.IsBounded K) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    Integrable (fun ξ : Euc d ↦ ‖𝓕 (K.indicator (1 : Euc d → ℂ)) ξ‖ ^ 2 / ‖ξ‖ ^ (d - s)) ∧
      ∫ x in K, ∫ y in K, ‖x - y‖ ^ (-s) =
        fourierConst d s *
          ∫ ξ : Euc d, ‖𝓕 (K.indicator (1 : Euc d → ℂ)) ξ‖ ^ 2 / ‖ξ‖ ^ (d - s) := by
  have hk : 0 < fourierConst d s := fourierConst_pos hs hsd
  have key := lintegral_norm_sub_rpow_eq_fourier hK hKb hs hsd
  have hFm := measurable_fourier_indicator hK hKb
  set F : Euc d → ℂ := 𝓕 (K.indicator (1 : Euc d → ℂ))
  have hker : IntegrableOn (fun p : Euc d × Euc d ↦ ‖p.1 - p.2‖ ^ (-s)) (K ×ˢ K)
      (volume.prod volume) :=
    integrableOn_norm_sub_rpow hKb hK hsd
  have hker0 : ∀ p : Euc d × Euc d, 0 ≤ ‖p.1 - p.2‖ ^ (-s) := fun p ↦
    Real.rpow_nonneg (norm_nonneg _) _
  have hG0 : ∀ ξ : Euc d, 0 ≤ ‖F ξ‖ ^ 2 / ‖ξ‖ ^ ((d : ℝ) - s) := fun ξ ↦
    div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hGm : Measurable fun ξ : Euc d ↦ ‖F ξ‖ ^ 2 / ‖ξ‖ ^ ((d : ℝ) - s) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal hker (Eventually.of_forall hker0)] at key
  have hGi : Integrable fun ξ : Euc d ↦ ‖F ξ‖ ^ 2 / ‖ξ‖ ^ ((d : ℝ) - s) := by
    have : Integrable fun ξ : Euc d ↦ fourierConst d s * (‖F ξ‖ ^ 2 / ‖ξ‖ ^ ((d : ℝ) - s)) :=
      (lintegral_ofReal_ne_top_iff_integrable (hGm.const_mul _).aestronglyMeasurable
        (Eventually.of_forall fun ξ ↦ mul_nonneg hk.le (hG0 ξ))).1
        (key ▸ ENNReal.ofReal_ne_top)
    refine (this.const_mul (fourierConst d s)⁻¹).congr (Eventually.of_forall fun ξ ↦ ?_)
    exact inv_mul_cancel_left₀ hk.ne' _
  refine ⟨hGi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal (hGi.const_mul _)
    (Eventually.of_forall fun ξ ↦ mul_nonneg hk.le (hG0 ξ)), integral_const_mul,
    ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hker0)
      (mul_nonneg hk.le (integral_nonneg hG0))] at key
  rw [← key, setIntegral_prod _ hker]

/-- `(ρ^d E_{d/2}(a²ρ²))' = ρ^{d-1} E_{d/2-1}(a²ρ²)` for the entire Bessel function `E_ν`: the
derivative of `ρ^ν J_ν(aρ)` with `ν = d/2`, without the powers of `a`. -/
private theorem hasDerivAt_pow_mul_besselJEntire (hd : 0 < d) (a : ℂ) (ρ : ℝ) :
    HasDerivAt
      (fun ρ : ℝ ↦ (ρ : ℂ) ^ d * Complex.besselJEntire ((d : ℂ) / 2) (a ^ 2 * (ρ : ℂ) ^ 2))
      ((ρ : ℂ) ^ (d - 1) * Complex.besselJEntire ((d : ℂ) / 2 - 1) (a ^ 2 * (ρ : ℂ) ^ 2)) ρ := by
  set ν : ℂ := (d : ℂ) / 2 with hν
  have h1 : HasDerivAt (fun z : ℂ ↦ z ^ d * Complex.besselJEntire ν (a ^ 2 * z ^ 2))
      ((ρ : ℂ) ^ (d - 1) * Complex.besselJEntire (ν - 1) (a ^ 2 * (ρ : ℂ) ^ 2)) (ρ : ℂ) := by
    have h2 := (Complex.hasDerivAt_besselJEntire ν (a ^ 2 * (ρ : ℂ) ^ 2)).comp (ρ : ℂ)
      ((hasDerivAt_pow 2 (ρ : ℂ)).const_mul (a ^ 2))
    refine ((hasDerivAt_pow d (ρ : ℂ)).mul h2).congr_deriv ?_
    have hrec := Complex.besselJEntire_eq_mul_sub_mul (ν - 1) (a ^ 2 * (ρ : ℂ) ^ 2)
    rw [show ν - 1 + 1 = ν by ring, show ν - 1 + 2 = ν + 1 by ring] at hrec
    have hpow : (ρ : ℂ) ^ d = (ρ : ℂ) ^ (d - 1) * ρ := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    have hdν : (d : ℂ) = 2 * ν := by
      rw [hν]
      ring
    simp only [hrec, Function.comp_def]
    rw [hpow, hdν]
    push_cast
    ring
  exact h1.comp_ofReal

/-- `∫_0^r J_{d/2-1}(aρ) ρ^{d/2} dρ = r^{d/2} J_{d/2}(ar) / a` for `a, r > 0` and `d > 0`. -/
private theorem integral_besselJ_mul_rpow_half (hd : 0 < d) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ ρ in (0 : ℝ)..r, Complex.besselJ ((d : ℂ) / 2 - 1) (a * ρ) * ((ρ ^ ((d : ℝ) / 2) : ℝ) : ℂ) =
      (a : ℂ)⁻¹ * ((r ^ ((d : ℝ) / 2) : ℝ) : ℂ) * Complex.besselJ ((d : ℂ) / 2) (a * r) := by
  set ν : ℝ := (d : ℝ) / 2 with hν
  have hνc : (d : ℂ) / 2 = (ν : ℂ) := by
    rw [hν]
    push_cast
    ring
  rw [hνc]
  -- the antiderivative `ρ^ν J_ν(aρ) / a`, written with the entire Bessel function
  set G : ℝ → ℂ := fun ρ ↦ (a : ℂ) ^ ((ν : ℂ) - 1) *
    ((ρ : ℂ) ^ d * Complex.besselJEntire ν ((a : ℂ) ^ 2 * (ρ : ℂ) ^ 2)) with hG
  set G' : ℝ → ℂ := fun ρ ↦ (a : ℂ) ^ ((ν : ℂ) - 1) *
    ((ρ : ℂ) ^ (d - 1) * Complex.besselJEntire ((ν : ℂ) - 1) ((a : ℂ) ^ 2 * (ρ : ℂ) ^ 2)) with hG'
  have hderiv : ∀ ρ : ℝ, HasDerivAt G (G' ρ) ρ := fun ρ ↦ by
    have h := (hasDerivAt_pow_mul_besselJEntire hd (a : ℂ) ρ).const_mul ((a : ℂ) ^ ((ν : ℂ) - 1))
    rwa [hνc] at h
  have hG'c : Continuous G' := by
    have := (Complex.differentiable_besselJEntire ((ν : ℂ) - 1)).continuous
    simp only [hG']
    fun_prop
  have hGG : ∀ ρ : ℝ, 0 < ρ →
      G' ρ = Complex.besselJ ((ν : ℂ) - 1) (a * ρ) * ((ρ ^ ν : ℝ) : ℂ) := by
    intro ρ hρ
    have h1 : ((ρ ^ ν : ℝ) : ℂ) = (ρ : ℂ) ^ (ν : ℂ) := Complex.ofReal_cpow hρ.le _
    have h2 : (ρ : ℂ) ^ ((ν : ℂ) - 1) * (ρ : ℂ) ^ (ν : ℂ) = (ρ : ℂ) ^ (d - 1) := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 hρ.ne'), ← Complex.cpow_natCast,
        Nat.cast_sub hd, Nat.cast_one, ← show (ν : ℂ) - 1 + ν = (d : ℂ) - 1 by rw [← hνc]; ring]
    rw [Complex.besselJ_eq_cpow_mul_besselJEntire, Complex.ofReal_mul_cpow ha.le, mul_pow, h1]
    simp only [hG']
    rw [← h2]
    ring
  have hint : ∫ ρ in (0 : ℝ)..r, Complex.besselJ ((ν : ℂ) - 1) (a * ρ) * ((ρ ^ ν : ℝ) : ℂ) =
      ∫ ρ in (0 : ℝ)..r, G' ρ := by
    rw [intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_of_le hr.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun ρ hρ ↦ (hGG ρ hρ.1).symm
  have hG0 : G 0 = 0 := by simp [hG, zero_pow hd.ne']
  rw [hint, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ρ _ ↦ hderiv ρ)
    (hG'c.intervalIntegrable _ _), hG0, sub_zero]
  have h1 : ((r ^ ν : ℝ) : ℂ) = (r : ℂ) ^ (ν : ℂ) := Complex.ofReal_cpow hr.le _
  have h2 : (r : ℂ) ^ (ν : ℂ) * (r : ℂ) ^ (ν : ℂ) = (r : ℂ) ^ d := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 hr.ne'), ← Complex.cpow_natCast,
      ← show (ν : ℂ) + ν = (d : ℂ) by rw [← hνc]; ring]
  have h4 : (a : ℂ) ^ ((ν : ℂ) - 1) = (a : ℂ) ^ (ν : ℂ) * (a : ℂ)⁻¹ := by
    rw [Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.2 ha.ne'), Complex.cpow_one, div_eq_mul_inv]
  rw [Complex.besselJ_eq_cpow_mul_besselJEntire, Complex.ofReal_mul_cpow ha.le, mul_pow, h1]
  simp only [hG]
  rw [← h2, h4]
  ring

/-- The Fourier transform of the indicator of a ball:
`𝓕 𝟙_{B(0, r)}(ξ) = r^{d/2} J_{d/2}(2πr|ξ|) / |ξ|^{d/2}`. -/
theorem fourier_indicator_ball {r : ℝ} (hr : 0 < r) {ξ : Euc d} (hξ : ξ ≠ 0) :
    𝓕 ((ball (0 : Euc d) r).indicator (1 : Euc d → ℂ)) ξ =
      ((r ^ ((d : ℝ) / 2) * realBesselJ ((d : ℝ) / 2) (2 * π * r * ‖ξ‖) / ‖ξ‖ ^ ((d : ℝ) / 2) : ℝ) :
        ℂ) := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · exact absurd (Subsingleton.elim ξ 0) hξ
    · exact h
  set ν : ℝ := (d : ℝ) / 2 with hν
  set a : ℝ := 2 * π * ‖ξ‖ with ha
  have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have ha0 : 0 < a := by
    have := Real.pi_pos
    positivity
  set φ : ℝ → ℂ := (Iio r).indicator 1 with hφ
  have hball : (ball (0 : Euc d) r).indicator (1 : Euc d → ℂ) = fun x ↦ φ ‖x‖ := by
    funext x
    simp only [hφ, indicator, mem_ball, dist_zero_right, mem_Iio, Pi.one_apply]
  have hφi : IntegrableOn (fun ρ : ℝ ↦ φ ρ * (ρ : ℂ) ^ (d - 1)) (Ioi 0) := by
    have h : (fun ρ : ℝ ↦ φ ρ * (ρ : ℂ) ^ (d - 1)) =
        (Iio r).indicator fun ρ ↦ (ρ : ℂ) ^ (d - 1) := by
      funext ρ
      by_cases hρ : ρ < r <;> simp [hφ, hρ]
    rw [h, IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iio, inter_comm, Ioi_inter_Iio]
    exact ((by fun_prop : Continuous fun ρ : ℝ ↦ (ρ : ℂ) ^ (d - 1)).integrableOn_Icc
      (a := 0) (b := r)).mono_set Ioo_subset_Icc_self
  have haC : (a : ℂ) = 2 * π * ‖ξ‖ := by
    rw [ha]
    push_cast
    ring
  have hint : ∫ ρ in Ioi (0 : ℝ), φ ρ * Complex.besselJ ((d : ℂ) / 2 - 1) (2 * π * ‖ξ‖ * ρ) *
      ((ρ ^ ((d : ℝ) / 2) : ℝ) : ℂ) =
        (a : ℂ)⁻¹ * ((r ^ ν : ℝ) : ℂ) * Complex.besselJ ((d : ℂ) / 2) (a * r) := by
    have h1 : ∫ ρ in Ioi (0 : ℝ), φ ρ * Complex.besselJ ((d : ℂ) / 2 - 1) (2 * π * ‖ξ‖ * ρ) *
        ((ρ ^ ((d : ℝ) / 2) : ℝ) : ℂ) = ∫ ρ in Ioi (0 : ℝ), (Iio r).indicator
          (fun ρ : ℝ ↦ Complex.besselJ ((d : ℂ) / 2 - 1) (a * ρ) *
            ((ρ ^ ((d : ℝ) / 2) : ℝ) : ℂ)) ρ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ ?_
      by_cases h : ρ < r <;> simp [hφ, h, haC]
    rw [h1, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
      integral_besselJ_mul_rpow_half hd ha0 hr]
  rw [hball, TauCeti.fourier_radial φ hφi hξ, hint]
  have h4 : Complex.besselJ ((d : ℂ) / 2) (a * r) = (realBesselJ ν (2 * π * r * ‖ξ‖) : ℂ) := by
    have he : a * r = 2 * π * r * ‖ξ‖ := by
      rw [ha]
      ring
    have hνc : (d : ℂ) / 2 = (ν : ℂ) := by
      rw [hν]
      push_cast
      ring
    rw [hνc, ← Complex.ofReal_mul, he, ofReal_realBesselJ]
    have := Real.pi_pos
    positivity
  have h5 : ‖ξ‖ ^ (1 - (d : ℝ) / 2) = ‖ξ‖ * (‖ξ‖ ^ ν)⁻¹ := by
    rw [← hν, Real.rpow_sub hξ0, Real.rpow_one, div_eq_mul_inv]
  rw [h4, h5, haC]
  have h6 : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hξ0.ne'
  have h7 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp

/-- `∫ |𝓕 𝟙_{B(0, r)}(ξ)|² |ξ|^{-s} dξ = ω_{d-1} r^d (2πr)^s ∫_0^∞ J_{d/2}(t)² t^{-1-s} dt`, by
polar coordinates. -/
private theorem integral_norm_sq_fourier_indicator_ball_div (hd : 0 < d) {r : ℝ} (hr0 : 0 < r)
    (s : ℝ) :
    ∫ ξ : Euc d, ‖𝓕 ((ball (0 : Euc d) r).indicator (1 : Euc d → ℂ)) ξ‖ ^ 2 / ‖ξ‖ ^ s =
      sphereArea d * (r ^ d * ((2 * π * r) ^ s *
        ∫ t in Ioi (0 : ℝ), realBesselJ ((d : ℝ) / 2) t ^ 2 / t ^ (1 + s))) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hπ := Real.pi_pos
  set I : ℝ := ∫ t in Ioi (0 : ℝ), realBesselJ ((d : ℝ) / 2) t ^ 2 / t ^ (1 + s) with hI
  set f : ℝ → ℝ := fun ρ ↦ r ^ d * realBesselJ ((d : ℝ) / 2) (2 * π * r * ρ) ^ 2 /
    ρ ^ ((d : ℝ) + s) with hf
  have h1 : ∫ ξ : Euc d, ‖𝓕 ((ball (0 : Euc d) r).indicator (1 : Euc d → ℂ)) ξ‖ ^ 2 / ‖ξ‖ ^ s =
      ∫ ξ : Euc d, f ‖ξ‖ := by
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0 : Euc d)] with ξ hξ
    have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    have hsq : ∀ x : ℝ, 0 < x → (x ^ ((d : ℝ) / 2)) ^ 2 = x ^ d := fun x hx ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_natCast x d]
      congr 1
      push_cast
      ring
    rw [fourier_indicator_ball hr0 hξ, Complex.norm_real, Real.norm_eq_abs, sq_abs, hf]
    dsimp only
    rw [div_pow, mul_pow, hsq r hr0, hsq _ hξ0, Real.rpow_add hξ0, Real.rpow_natCast, div_div]
  have h2 : ∫ ρ in Ioi (0 : ℝ), ρ ^ (d - 1) • f ρ = r ^ d * ((2 * π * r) ^ s * I) := by
    set g : ℝ → ℝ := fun t ↦ realBesselJ ((d : ℝ) / 2) t ^ 2 / t ^ (1 + s) with hg
    have hc' : 0 < 2 * π * r := by positivity
    have h3 : ∫ ρ in Ioi (0 : ℝ), ρ ^ (d - 1) • f ρ =
        ∫ ρ in Ioi (0 : ℝ), r ^ d * (2 * π * r) ^ (1 + s) * g (2 * π * r * ρ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : 0 < ρ) ↦ ?_
      have h4 : ρ ^ ((d : ℝ) + s) = ρ ^ (d - 1) * ρ ^ (1 + s) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hρ, Nat.cast_sub hd, Nat.cast_one]
        ring_nf
      have h5 : ρ ^ (d - 1) ≠ 0 := pow_ne_zero _ hρ.ne'
      have h6 : (2 * π * r) ^ (1 + s) ≠ 0 := (Real.rpow_pos_of_pos hc' _).ne'
      have h7 : ρ ^ (1 + s) ≠ 0 := (Real.rpow_pos_of_pos hρ _).ne'
      simp only [hf, hg, smul_eq_mul]
      rw [h4, Real.mul_rpow hc'.le hρ.le]
      field_simp
    rw [h3, integral_const_mul, integral_comp_mul_left_Ioi g 0 hc', mul_zero, smul_eq_mul,
      Real.rpow_add hc', Real.rpow_one, hI]
    have : (2 * π * r) ≠ 0 := hc'.ne'
    field_simp
  rw [h1, integral_fun_norm_addHaar volume f, finrank_euclideanSpace_fin, h2, measureReal_def,
    EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by
      have := Real.Gamma_pos_of_pos (show (0 : ℝ) < (d : ℝ) / 2 + 1 by positivity)
      positivity), nsmul_eq_mul, smul_eq_mul]
  have h8 : √π ^ d = π ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hπ.le]
    ring_nf
  rw [h8, sphereArea]
  ring

/-- **Proposition 3.** Let `D = B(0, r)` with `r = (d |Λ|⁻¹ / ω_{d-1})^{1/d}`. Then `|D| |Λ| = 1`
and `π^{s-d/2} Γ((d-s)/2) / (Γ(s/2) |Λ|^{1-s/d}) I_ν^D(d - s) = d (2π (d / ω_{d-1})^{1/d})^s ∫_0^∞
J_{d/2}(t)² t^{-1-s} dt`. -/
theorem proposition3 (Λ : Submodule ℤ (Euc d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ] {s : ℝ}
    (hs : 0 < s) (hsd : s < d) {r : ℝ}
    (hr : r = (d * (ZLattice.covolume Λ)⁻¹ / sphereArea d) ^ (1 / (d : ℝ))) :
    volume.real (ball (0 : Euc d) r) * ZLattice.covolume Λ = 1 ∧
      π ^ (s - (d : ℝ) / 2) * Real.Gamma ((d - s) / 2) /
          (Real.Gamma (s / 2) * ZLattice.covolume Λ ^ (1 - s / d)) *
          contEnergy (dualMeasure Λ) (ball 0 r) (d - s) =
        d * (2 * π * (d / sphereArea d) ^ (1 / (d : ℝ))) ^ s *
          ∫ t in Ioi (0 : ℝ), realBesselJ ((d : ℝ) / 2) t ^ 2 / t ^ (1 + s) := by
  have hd : 0 < d := by exact_mod_cast hs.trans hsd
  have hπ := Real.pi_pos
  have : (0 : ℝ) < d := by exact_mod_cast hd
  set c : ℝ := ZLattice.covolume Λ with hc
  have hc0 : 0 < c := ZLattice.covolume_pos Λ
  have hω : 0 < sphereArea d := sphereArea_pos hd
  have hb : 0 < d * c⁻¹ / sphereArea d := by positivity
  have hr0 : 0 < r := hr ▸ Real.rpow_pos_of_pos hb _
  have hvol : volume.real (ball (0 : Euc d) r) * c = 1 := by
    rw [measureReal_def, hr, volume_ball_rearrangement hd (inv_nonneg.2 hc0.le),
      ENNReal.toReal_ofReal (inv_nonneg.2 hc0.le), inv_mul_cancel₀ hc0.ne']
  refine ⟨hvol, ?_⟩
  have hds : (0 : ℝ) < d - s := by linarith
  have hF := (integral_norm_sub_rpow_eq_fourier (d := d) (K := ball 0 r) measurableSet_ball
    isBounded_ball hds (by linarith)).2
  rw [show (d : ℝ) - (d - s) = s by ring] at hF
  rw [contEnergy_dualMeasure, ← hc, hF,
    integral_norm_sq_fourier_indicator_ball_div hd hr0]
  have hk : fourierConst d (d - s) =
      π ^ ((d : ℝ) / 2 - s) * Real.Gamma (s / 2) / Real.Gamma ((d - s) / 2) := by
    rw [fourierConst, show (d : ℝ) - s - (d : ℝ) / 2 = (d : ℝ) / 2 - s by ring,
      show (d : ℝ) - (d - s) = s by ring]
  have hrd : r ^ d = d * c⁻¹ / sphereArea d := by
    rw [hr, one_div, Real.rpow_inv_natCast_pow hb.le hd.ne']
  have hrs : r ^ s = (d / sphereArea d) ^ (s / d) * (c ^ (s / d))⁻¹ := by
    rw [hr, ← Real.rpow_mul hb.le, one_div_mul_eq_div,
      show (d : ℝ) * c⁻¹ / sphereArea d = d / sphereArea d * c⁻¹ by ring,
      Real.mul_rpow (by positivity) (inv_nonneg.2 hc0.le), Real.inv_rpow hc0.le]
  have hR : (2 * π * (d / sphereArea d) ^ (1 / (d : ℝ))) ^ s =
      (2 * π) ^ s * (d / sphereArea d) ^ (s / d) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      one_div_mul_eq_div]
  have hcs : c ^ (1 - s / d) = c * (c ^ (s / d))⁻¹ := by
    rw [Real.rpow_sub hc0, Real.rpow_one, div_eq_mul_inv]
  have hπs : π ^ ((d : ℝ) / 2 - s) = (π ^ (s - (d : ℝ) / 2))⁻¹ := by
    rw [← Real.rpow_neg hπ.le, neg_sub]
  rw [hk, Real.mul_rpow (by positivity) hr0.le, hrd, hrs, hR, hcs, hπs]
  have h1 : Real.Gamma (s / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hs)).ne'
  have h2 : Real.Gamma ((d - s) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hds)).ne'
  have : π ^ (s - (d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hπ _).ne'
  have h4 : c ^ (s / d) ≠ 0 := (Real.rpow_pos_of_pos hc0 _).ne'
  field_simp

end PeriodicRiesz
