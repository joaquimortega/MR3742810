/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Potential.Sums
public import TauCeti.Analysis.Fourier.Poisson.Lattice
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Poisson summation and the relation of `F_{s,Λ}` with `ζ_Λ(s; x)`

Section 1.1 of the paper: for `Re s > d` and `x ∉ Λ`,
`F_{s,Λ}(x) = ζ_Λ(s; x) + 2π^{d/2} |Λ|⁻¹ / (Γ(s/2) (d - s))`,
so that `F_{s,Λ}` gives the analytic continuation of the Epstein–Hurwitz zeta function.

The proof writes `|x+v|^{-s}` as an integral of Gaussians over `(0, ∞)`, cuts at `t = 1`, and
applies Poisson summation to the part over `(0, 1]` (`tsum_integral_Ioc_exp_eq`).
-/

public section

open MeasureTheory Metric Set Filter Module Topology
open scoped ENNReal Real

namespace PeriodicRiesz

variable {d : ℕ}

variable (Λ : Submodule ℤ (Euc d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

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

/-- The integrals `∫_0^1 e^{-|x+v|² t} t^{σ/2-1} dt` are summable over `v ∈ Λ` for `σ > d`. -/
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
  filter_upwards
    [eventually_one_le_sq_of_summable_exp (summable_exp_neg_norm_add_sq_half Λ x)] with v hv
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

/-- The term of the dual lattice vector `w` in the Poisson formula for the integrand of the
integral over `(0, 1]`. -/
private noncomputable def dualMode (s : ℂ) (x w : Euc d) (t : ℝ) : ℂ :=
  Complex.exp (2 * π * Complex.I * (inner ℝ x w : ℝ)) *
    ((((π / t) ^ ((d : ℝ) / 2) * Real.exp (-(π ^ 2 * ‖w‖ ^ 2 / t)) : ℝ) : ℂ) *
      ((t : ℂ) ^ (s / 2 - 1) / Complex.Gamma (s / 2)))

private lemma norm_dualMode (s : ℂ) (x w : Euc d) {t : ℝ} (ht : 0 < t) :
    ‖dualMode s x w t‖ = ‖(Complex.Gamma (s / 2))⁻¹‖ *
      ((π / t) ^ ((d : ℝ) / 2) * Real.exp (-(π ^ 2 * ‖w‖ ^ 2 / t)) * t ^ (s.re / 2 - 1)) := by
  rw [dualMode, norm_mul, norm_exp_two_pi_I_mul, one_mul]
  exact norm_ofReal_mul_cpow_div_Gamma (by positivity) ht s

private lemma integral_dualMode (s : ℂ) (x w : Euc d) :
    ∫ t in Ioc (0 : ℝ) 1, dualMode s x w t =
      Complex.exp (2 * π * Complex.I * (inner ℝ x w : ℝ)) * farTerm d s ‖w‖ := by
  simp only [dualMode, integral_const_mul]
  rfl

/-- The integral of the term `w = 0`. -/
private lemma integral_dualMode_zero {s : ℂ} (hs : (d : ℝ) < s.re) (x : Euc d) :
    IntegrableOn (dualMode s x 0) (Ioc 0 1) ∧ ∫ t in Ioc (0 : ℝ) 1, dualMode s x 0 t =
      2 * (π : ℂ) ^ ((d : ℂ) / 2) / (Complex.Gamma (s / 2) * (s - d)) := by
  set z : ℂ := (s - d) / 2 - 1 with hz
  have hzre : -1 < z.re := by
    simp only [hz, Complex.sub_re, Complex.div_ofNat_re, Complex.natCast_re, Complex.one_re]
    linarith
  have hF0 : EqOn (dualMode s x 0)
      (fun t : ℝ ↦ (π : ℂ) ^ ((d : ℂ) / 2) / Complex.Gamma (s / 2) * (t : ℂ) ^ z) (Ioc 0 1) := by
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
    simp only [dualMode, inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      one_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      neg_zero, Real.exp_zero, mul_one, h1, h2]
    ring
  have hint : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ z) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_cpow' hzre)
  refine ⟨IntegrableOn.congr_fun (hint.const_mul _) hF0.symm measurableSet_Ioc, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc hF0, integral_const_mul,
    integral_cpow_Ioc_zero_one hzre, show z + 1 = (s - d) / 2 by rw [hz]; ring, inv_div]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The integral of the sum over the dual lattice can be computed term by term: the term `w = 0`
gives the pole at `s = d`, and the others give the second sum of (1). -/
private lemma integral_tsum_dualMode {s : ℂ} (hs : (d : ℝ) < s.re) (x : Euc d) :
    ∫ t in Ioc (0 : ℝ) 1, ∑' w : dualLattice Λ, dualMode s x w t =
      2 * (π : ℂ) ^ ((d : ℂ) / 2) / (Complex.Gamma (s / 2) * (s - d)) +
      ∑' w : {w : dualLattice Λ // w ≠ 0},
        Complex.exp (2 * π * Complex.I * (inner ℝ x (w : Euc d) : ℝ)) *
          farTerm d s ‖(w : Euc d)‖ := by
  have hint : ∀ w : dualLattice Λ, IntegrableOn (dualMode s x w) (Ioc 0 1) := by
    intro w
    by_cases hw : w = 0
    · rw [hw]
      exact (integral_dualMode_zero hs x).1
    refine Integrable.mono' ((integrableOn_farIntegrand d (norm_coe_ne_zero ⟨w, hw⟩)
      (s.re / 2 - 1)).const_mul ‖(Complex.Gamma (s / 2))⁻¹‖)
      (Measurable.aestronglyMeasurable ?_) ?_
    · unfold dualMode
      fun_prop
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht ↦ ?_)
      exact (norm_dualMode s x _ ht.1).le
  have hsum : Summable fun w : dualLattice Λ ↦ ∫ t in Ioc (0 : ℝ) 1, ‖dualMode s x w t‖ := by
    have h := summable_exp_neg_norm_add_sq_half (dualLattice Λ) 0
    simp only [zero_add] at h
    refine ((summable_integral_farIntegrand d h (s.re / 2 - 1)).mul_left
      ‖(Complex.Gamma (s / 2))⁻¹‖).congr fun w ↦ ?_
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ (norm_dualMode s x _ ht.1).symm
  have hsum' : Summable fun w : dualLattice Λ ↦ ∫ t in Ioc (0 : ℝ) 1, dualMode s x w t :=
    Summable.of_norm_bounded hsum fun w ↦ norm_integral_le_integral_norm _
  rw [← integral_tsum_of_summable_integral_norm hint hsum,
    tsum_eq_apply_add_tsum_ne hsum' 0, ZeroMemClass.coe_zero, (integral_dualMode_zero hs x).2]
  congr 1
  exact tsum_congr fun w ↦ integral_dualMode s x _

/-- The sum over `v ∈ Λ` of the integrals over `(0, 1]` of the Gaussians, after the interchange of
sum and integral and Poisson summation under the integral. -/
private lemma tsum_integral_Ioc_exp_eq_integral_tsum_dualMode {s : ℂ} (hs : (d : ℝ) < s.re)
    (x : Euc d) :
    ∑' v : Λ, ∫ t in Ioc (0 : ℝ) 1, (Real.exp (-(‖x + v‖ ^ 2 * t)) : ℂ) *
        ((t : ℂ) ^ (s / 2 - 1) / Complex.Gamma (s / 2)) =
      ((ZLattice.covolume Λ : ℝ) : ℂ)⁻¹ *
        ∫ t in Ioc (0 : ℝ) 1, ∑' w : dualLattice Λ, dualMode s x w t := by
  have hσ : 0 < s.re := (Nat.cast_nonneg d).trans_lt hs
  set G : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (s / 2 - 1) / Complex.Gamma (s / 2) with hG
  have hswap : ∑' v : Λ, ∫ t in Ioc (0 : ℝ) 1, (Real.exp (-(‖x + v‖ ^ 2 * t)) : ℂ) * G t =
      ∫ t in Ioc (0 : ℝ) 1, ∑' v : Λ, (Real.exp (-(‖x + v‖ ^ 2 * t)) : ℂ) * G t := by
    refine integral_tsum_of_summable_integral_norm
      (fun v ↦ integrableOn_exp_mul_cpow_div_Gamma_Ioc (sq_nonneg _) hσ) ?_
    refine ((summable_integral_exp_mul_rpow Λ hs x).mul_left
      ‖(Complex.Gamma (s / 2))⁻¹‖).congr fun v ↦ ?_
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
      (norm_ofReal_mul_cpow_div_Gamma (Real.exp_pos _).le ht.1 s).symm
  rw [hswap, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  rw [tsum_mul_right, tsum_exp_neg_mul_norm_add_sq Λ ht.1 x, mul_assoc, ← tsum_mul_right]
  congr 1
  refine tsum_congr fun w ↦ ?_
  simp only [dualMode, hG]
  ring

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
  rw [tsum_integral_Ioc_exp_eq_integral_tsum_dualMode Λ hs x, integral_tsum_dualMode Λ hs x]
  ring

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
    cpow_neg_eq_nearTerm_add (lt_of_le_of_ne (norm_nonneg _) (norm_add_coe_ne_zero hx v).symm) hσ
  have hfar : Summable fun v : Λ ↦ ∫ t in Ioc (0 : ℝ) 1,
      (Real.exp (-(‖x + v‖ ^ 2 * t)) : ℂ) *
        ((t : ℂ) ^ (s / 2 - 1) / Complex.Gamma (s / 2)) :=
    (hzeta.sub hnear).congr fun v ↦ by rw [hsplit v, add_sub_cancel_left]
  rw [periodicRiesz, epsteinHurwitz, tsum_congr hsplit, hnear.tsum_add hfar,
    tsum_integral_Ioc_exp_eq Λ hs x,
    show (s : ℂ) - d = -(d - s) by ring, mul_neg, div_neg]
  ring

end PeriodicRiesz
