/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Potential.Fourier
public import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.GaussSummation
import TauCeti.Analysis.SpecialFunctions.Beta.Trigonometric
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic

/-!
# The integral of the square of a Bessel function

The second part of Proposition 3 of J. Marzo and J. Ortega-Cerdà, *Expected Riesz energy of some
determinantal processes on flat tori*, Constr. Approx. 47 (2018), 75–88: the value of
`∫_0^∞ J_{d/2}(t)² t^{-1-s} dt` for `0 < s < d`, with Gamma functions (`integral_realBesselJ_sq`)
and with `₂F₁` at `1` (`integral_realBesselJ_sq_eq_hypergeometric`). The paper takes the integral
from tables; here it is obtained from Neumann's formula for `J_{n/2}²` (`realBesselJ_half_sq`) and
Weber's integral (`integral_realBesselJ_mul_rpow`). See item 5 of Section 2 and item 2 of Section 3
of `NOTEBOOK.md`.

## Implementation notes

Neumann's formula compares two power series: the Cauchy product for `J_{n/2}²` and the integral,
term by term, of the series of `J_n(2t cos θ)`. Weber's integral writes `t ^ (-(n + s + 2))` as an
integral of Gaussian functions, exchanges the integrals, and ends with
`integral_exp_neg_sq_div_mul_rpow` of `Potential/Fourier`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped Real

namespace PeriodicRiesz

/-- The real power series of `J_ν(t)` for `t > 0`, seen in `ℂ`. -/
private lemma hasSum_ofReal_besselJ (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun j : ℕ ↦ (((-1) ^ j * (t / 2) ^ (2 * (j : ℝ) + ν) /
      (j.factorial * Real.Gamma (j + ν + 1)) : ℝ) : ℂ)) (Complex.besselJ ν t) := by
  refine (Complex.hasSum_besselJ ν t).congr_fun fun j ↦ ?_
  push_cast [Complex.ofReal_cpow (show (0 : ℝ) ≤ t / 2 by positivity),
    ← Complex.Gamma_ofReal]
  rfl

/-- For real `ν` and `t > 0` the values of `J_ν(t)` are real. -/
theorem ofReal_realBesselJ (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    ((realBesselJ ν t : ℝ) : ℂ) = Complex.besselJ ν t := by
  refine Complex.ext (by simp [realBesselJ]) ?_
  have h := Complex.hasSum_im (hasSum_ofReal_besselJ ν ht)
  simp only [Complex.ofReal_im] at h ⊢
  exact hasSum_zero.unique h |>.symm ▸ rfl

/-- The real power series of `J_ν(t)` for `t > 0`. -/
private lemma hasSum_realBesselJ (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun j : ℕ ↦ (-1) ^ j * (t / 2) ^ (2 * (j : ℝ) + ν) /
      (j.factorial * Real.Gamma (j + ν + 1))) (realBesselJ ν t) := by
  rw [← Complex.hasSum_ofReal, ofReal_realBesselJ ν ht]
  exact hasSum_ofReal_besselJ ν ht

/-- The power series of `J_n(t)` for a natural order `n`. -/
private lemma hasSum_realBesselJ_natCast (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun j : ℕ ↦ (-1) ^ j * (t / 2) ^ (n + 2 * j) /
      (j.factorial * (n + j).factorial)) (realBesselJ n t) := by
  refine (hasSum_realBesselJ n ht).congr_fun fun j ↦ ?_
  rw [show 2 * (j : ℝ) + n = ((n + 2 * j : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
    show (j : ℝ) + n + 1 = ((n + j : ℕ) : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]

/-- `J_n` is continuous for a natural order `n`. -/
private lemma continuous_realBesselJ_natCast (n : ℕ) : Continuous (realBesselJ n) := by
  have h : Continuous (Complex.besselJ n) := continuous_iff_continuousAt.2 fun z ↦ by
    simpa using (Complex.analyticAt_besselJ_int n z).continuousAt
  have := Complex.continuous_re.comp (h.comp Complex.continuous_ofReal)
  exact this.congr fun t ↦ by simp [realBesselJ]

/-- `|J_n(t)| ≤ 1` for an integer `n ≥ 0`. -/
theorem abs_realBesselJ_natCast_le_one (n : ℕ) (t : ℝ) : |realBesselJ n t| ≤ 1 := by
  have h := Complex.integral_exp_mul_sub_mul_sin_mul_I n t
  have hb : ‖∫ θ in (0 : ℝ)..2 * π,
      Complex.exp ((((n : ℤ) : ℂ) * θ - t * Real.sin θ) * Complex.I)‖ ≤ 1 * |2 * π - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ le_of_eq ?_
    rw [show (((n : ℤ) : ℂ) * θ - t * Real.sin θ) = ((n * θ - t * Real.sin θ : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  rw [h, sub_zero, abs_of_pos Real.two_pi_pos, one_mul, norm_mul, Int.cast_natCast] at hb
  have h2 : ‖(2 : ℂ) * π‖ = 2 * π := by
    simp [abs_of_pos Real.pi_pos]
  rw [h2] at hb
  have h1 : ‖Complex.besselJ n t‖ ≤ 1 :=
    le_of_mul_le_mul_left (by simpa using hb) Real.two_pi_pos
  simpa [realBesselJ] using (Complex.abs_re_le_norm _).trans h1

/-- `∫_0^{π/2} cos^s θ dθ = (√π/2) Γ((s+1)/2) / Γ(s/2+1)` for `s > -1`. -/
private lemma integral_cos_rpow_Ioo {s : ℝ} (hs : -1 < s) :
    ∫ θ in Ioo (0 : ℝ) (π / 2), Real.cos θ ^ s =
      √π / 2 * Real.Gamma ((s + 1) / 2) / Real.Gamma (s / 2 + 1) := by
  have h := Complex.integral_sin_cpow_mul_cos_cpow (a := ((1 / 2 : ℝ) : ℂ))
    (b := (((s + 1) / 2 : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; norm_num)
    (by rw [Complex.ofReal_re]; linarith)
  have h1 : ∫ θ in (0 : ℝ)..(π / 2), (Real.sin θ : ℂ) ^ (2 * ((1 / 2 : ℝ) : ℂ) - 1) *
      (Real.cos θ : ℂ) ^ (2 * (((s + 1) / 2 : ℝ) : ℂ) - 1) =
      ((∫ θ in (0 : ℝ)..(π / 2), Real.cos θ ^ s : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le (by positivity)] at hθ
    have hc : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    rw [show (2 * ((1 / 2 : ℝ) : ℂ) - 1) = 0 by push_cast; ring,
      show 2 * (((s + 1) / 2 : ℝ) : ℂ) - 1 = (s : ℂ) by push_cast; ring,
      Complex.cpow_zero, one_mul, Complex.ofReal_cpow hc]
  rw [h1, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    show (1 / 2 : ℝ) + (s + 1) / 2 = s / 2 + 1 by ring, Real.Gamma_one_half_eq] at h
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity)]
  have h2 : ∫ θ in (0 : ℝ)..(π / 2), Real.cos θ ^ s =
      1 / 2 * (√π * Real.Gamma ((s + 1) / 2) / Real.Gamma (s / 2 + 1)) := by
    apply Complex.ofReal_injective
    rw [h]
    push_cast
    rfl
  rw [h2]
  ring

/-- The duplication formula at the half integers:
`Γ((n+1)/2) Γ(n/2+1) = n! 2^{-n} √π`. -/
theorem Gamma_half_mul_Gamma_half_add_one (n : ℕ) :
    Real.Gamma (((n : ℝ) + 1) / 2) * Real.Gamma ((n : ℝ) / 2 + 1) =
      n.factorial * (2 ^ n)⁻¹ * √π := by
  have h := Real.Gamma_mul_Gamma_add_half (((n : ℝ) + 1) / 2)
  rwa [show ((n : ℝ) + 1) / 2 + 1 / 2 = (n : ℝ) / 2 + 1 by ring,
    show 2 * (((n : ℝ) + 1) / 2) = (n : ℝ) + 1 by ring, Real.Gamma_nat_eq_factorial,
    show 1 - ((n : ℝ) + 1) = -(n : ℝ) by ring, Real.rpow_neg zero_le_two,
    Real.rpow_natCast] at h

/-- The power series of `J_{n/2}(t)²`, a Cauchy product. -/
private lemma hasSum_realBesselJ_half_sq (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ ↦ (-1) ^ k * (t / 2) ^ (n + 2 * k) * (n + 2 * k).factorial /
      ((n + k).factorial * k.factorial * Real.Gamma ((n : ℝ) / 2 + k + 1) ^ 2))
      (realBesselJ ((n : ℝ) / 2) t ^ 2) := by
  set ν : ℝ := (n : ℝ) / 2 with hν
  set z : ℂ := -((t : ℂ) / 2) ^ 2 with hz
  have h := (Complex.hasSum_regularizedHGFun_zero_singleton_mul ((ν : ℂ) + 1) ((ν : ℂ) + 1)
    z).mul_left (((t : ℂ) / 2) ^ n)
  have hJ : Complex.besselJ ν t =
      ((t : ℂ) / 2) ^ (ν : ℂ) * Complex.regularizedHGFun 0 {(ν : ℂ) + 1} z := by
    rw [Complex.besselJ_def]
  have hpow : (((t : ℂ) / 2) ^ (ν : ℂ)) ^ 2 = ((t : ℂ) / 2) ^ n := by
    rw [← Complex.cpow_nat_mul, show ((2 : ℕ) : ℂ) * (ν : ℂ) = (n : ℂ) by
      rw [hν]; push_cast; ring, Complex.cpow_natCast]
  rw [← Complex.hasSum_ofReal, Complex.ofReal_pow, ofReal_realBesselJ ν ht, hJ, mul_pow, hpow,
    sq (Complex.regularizedHGFun 0 {(ν : ℂ) + 1} z)]
  refine h.congr_fun fun k ↦ ?_
  have hasc : (ascPochhammer ℂ k).eval ((ν : ℂ) + 1 + ((ν : ℂ) + 1) + k - 1) =
      ((n + 2 * k).factorial : ℂ) / (n + k).factorial := by
    rw [show (ν : ℂ) + 1 + ((ν : ℂ) + 1) + k - 1 = (((n + k) + 1 : ℕ) : ℂ) by
      rw [hν]; push_cast; ring, eq_div_iff (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)),
      ← ascPochhammer_eval_cast, ascPochhammer_nat_eq_ascFactorial, mul_comm]
    rw [show n + 2 * k = n + k + k by ring, ← Nat.factorial_mul_ascFactorial (n + k) k]
    push_cast
    rfl
  have hΓ : Complex.Gamma ((ν : ℂ) + 1 + k) = (Real.Gamma (ν + k + 1) : ℂ) := by
    rw [← Complex.Gamma_ofReal]
    congr 1
    push_cast
    ring
  rw [hasc, hΓ, hz]
  push_cast
  rw [neg_pow (((t : ℂ) / 2) ^ 2), ← pow_mul, pow_add]
  ring

/-- Neumann's formula `J_{n/2}(t)² = (2/π) ∫_0^{π/2} J_n(2t cos θ) dθ`. -/
theorem realBesselJ_half_sq (n : ℕ) {t : ℝ} (ht : 0 < t) :
    realBesselJ ((n : ℝ) / 2) t ^ 2 =
      2 / π * ∫ θ in Ioo (0 : ℝ) (π / 2), realBesselJ n (2 * t * Real.cos θ) := by
  set F : ℕ → ℝ → ℝ := fun k θ ↦ (-1) ^ k * t ^ (n + 2 * k) /
    (k.factorial * (n + k).factorial) * Real.cos θ ^ (n + 2 * k) with hF
  have hFint (k : ℕ) : IntegrableOn (F k) (Ioo 0 (π / 2)) :=
    ((by fun_prop : Continuous (F k)).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hsum : Summable fun k ↦ ∫ θ in Ioo (0 : ℝ) (π / 2), ‖F k θ‖ := by
    have hbound : Summable fun k : ℕ ↦ t ^ n * ((t ^ 2) ^ k / k.factorial) * (π / 2) :=
      ((Real.summable_pow_div_factorial (t ^ 2)).mul_left _).mul_right _
    refine hbound.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have hle : ∀ θ, ‖F k θ‖ ≤ t ^ n * ((t ^ 2) ^ k / k.factorial) := fun θ ↦ by
      have h1 : |Real.cos θ| ^ (n + 2 * k) ≤ 1 :=
        pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
      have h2 : (1 : ℝ) ≤ (n + k).factorial := by exact_mod_cast (n + k).factorial_pos
      have h3 : t ^ (n + 2 * k) / (k.factorial * (n + k).factorial) ≤
          t ^ (n + 2 * k) / k.factorial :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (le_mul_of_one_le_right (by positivity) h2)
      rw [hF, Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_pow (Real.cos θ), abs_of_nonneg (pow_nonneg ht.le _),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ k.factorial * (n + k).factorial)]
      refine (mul_le_of_le_one_right (by positivity) h1).trans (h3.trans_eq ?_)
      rw [pow_add, pow_mul, mul_div_assoc]
    refine (integral_mono (hFint k).norm (integrableOn_const (by simp)) hle).trans_eq ?_
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by positivity), sub_zero, smul_eq_mul,
      mul_comm]
  have hR : HasSum (fun k ↦ ∫ θ in Ioo (0 : ℝ) (π / 2), F k θ)
      (∫ θ in Ioo (0 : ℝ) (π / 2), realBesselJ n (2 * t * Real.cos θ)) := by
    have h := hasSum_integral_of_summable_integral_norm hFint hsum
    have heq : ∫ θ in Ioo (0 : ℝ) (π / 2), ∑' k, F k θ =
        ∫ θ in Ioo (0 : ℝ) (π / 2), realBesselJ n (2 * t * Real.cos θ) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
      have hc : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      refine ((hasSum_realBesselJ_natCast n (by positivity)).congr_fun fun k ↦ ?_).tsum_eq
      rw [hF, show 2 * t * Real.cos θ / 2 = t * Real.cos θ by ring, mul_pow]
      ring
    rwa [heq] at h
  refine (hasSum_realBesselJ_half_sq n ht).unique ((hR.mul_left (2 / π)).congr_fun fun k ↦ ?_)
  set m := n + 2 * k with hm
  have hmk : (n : ℝ) / 2 + k + 1 = (m : ℝ) / 2 + 1 := by
    rw [hm]; push_cast; ring
  have hcos : ∫ θ in Ioo (0 : ℝ) (π / 2), Real.cos θ ^ m =
      √π / 2 * Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma ((m : ℝ) / 2 + 1) := by
    simpa only [Real.rpow_natCast] using
      integral_cos_rpow_Ioo (s := m) (by linarith [m.cast_nonneg (α := ℝ)])
  have hΓ : Real.Gamma ((m : ℝ) / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG : Real.Gamma (((m : ℝ) + 1) / 2) =
      m.factorial * (2 ^ m)⁻¹ * √π / Real.Gamma ((m : ℝ) / 2 + 1) :=
    (eq_div_iff hΓ).2 (Gamma_half_mul_Gamma_half_add_one m)
  have hπ : √π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  simp only [hF, ← hm]
  rw [integral_const_mul, hcos, hG, hmk, div_pow]
  field_simp
  rw [hπ]

/-- `|J_n(t)| ≤ e t^n` for `0 < t ≤ 1`. -/
private lemma abs_realBesselJ_natCast_le_pow (n : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    |realBesselJ n t| ≤ Real.exp 1 * t ^ n := by
  have he : HasSum (fun k : ℕ ↦ t ^ n * (1 ^ k / k.factorial)) (t ^ n * Real.exp 1) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)).mul_left _
  rw [mul_comm, ← Real.norm_eq_abs, ← (hasSum_realBesselJ_natCast n ht).tsum_eq]
  refine tsum_of_norm_bounded he fun k ↦ ?_
  have h1 : (t / 2) ^ (n + 2 * k) ≤ t ^ n :=
    (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
      (pow_le_pow_of_le_one ht.le ht1 (by lia))
  have h2 : (1 : ℝ) ≤ (n + k).factorial := by exact_mod_cast (n + k).factorial_pos
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (t / 2) ^ (n + 2 * k)),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ k.factorial * (n + k).factorial),
    mul_one_div]
  exact div_le_div₀ (by positivity) h1 (by positivity)
    (le_mul_of_one_le_right (by positivity) h2)

/-- `J_n(t) t^{-1-s}` is integrable on `(0, ∞)` for `0 < s < n`. -/
private lemma integrableOn_realBesselJ_mul_rpow {n : ℕ} {s : ℝ} (hs : 0 < s) (hsn : s < n) :
    IntegrableOn (fun t ↦ realBesselJ n t * t ^ (-1 - s)) (Ioi 0) := by
  have hmeas (S : Set ℝ) : AEStronglyMeasurable (fun t ↦ realBesselJ n t * t ^ (-1 - s))
      (volume.restrict S) :=
    ((continuous_realBesselJ_natCast n).measurable.mul
      (measurable_id.pow_const _)).aestronglyMeasurable
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have hg : IntegrableOn (fun t : ℝ ↦ Real.exp 1 * t ^ ((n : ℝ) - 1 - s)) (Ioc 0 1) := by
      refine Integrable.const_mul ?_ _
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine hg.mono' (hmeas _) ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht ↦ ?_))
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _),
      show (n : ℝ) - 1 - s = n + (-1 - s) by ring, Real.rpow_add ht.1, Real.rpow_natCast,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (abs_realBesselJ_natCast_le_pow n ht.1 ht.2)
      (Real.rpow_nonneg ht.1.le _)
  · refine (integrableOn_Ioi_rpow_of_lt (a := -1 - s) (by linarith) one_pos).mono' (hmeas _)
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht ↦ ?_))
    have ht0 : (0 : ℝ) < t := one_pos.trans ht
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
    exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _)
      (abs_realBesselJ_natCast_le_one n t)

/-- `∫_0^∞ J_n(t) t^{n+1} e^{-u t²} dt = (2u)^{-n-1} e^{-1/(4u)}` for `u > 0`. -/
private lemma integral_realBesselJ_mul_exp_neg_sq (n : ℕ) {u : ℝ} (hu : 0 < u) :
    ∫ t in Ioi (0 : ℝ), realBesselJ n t * t ^ (n + 1) * Real.exp (-(u * t ^ 2)) =
      ((2 * u) ^ (n + 1))⁻¹ * Real.exp (-(1 / (4 * u))) := by
  set F : ℕ → ℝ → ℝ := fun k t ↦ (-1) ^ k / (2 ^ (n + 2 * k) * k.factorial * (n + k).factorial) *
    (t ^ (2 * n + 2 * k + 1) * Real.exp (-(u * t ^ 2))) with hF
  have hmom (k : ℕ) :
      IntegrableOn (fun t : ℝ ↦ t ^ (2 * n + 2 * k + 1) * Real.exp (-(u * t ^ 2))) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t ^ (2 * n + 2 * k + 1) * Real.exp (-(u * t ^ 2)) =
        (n + k).factorial / (2 * u ^ (n + k + 1)) := by
    have hq : (-1 : ℝ) < ((2 * n + 2 * k + 1 : ℕ) : ℝ) := by
      linarith [(2 * n + 2 * k + 1).cast_nonneg (α := ℝ)]
    constructor
    · refine (integrableOn_rpow_mul_exp_neg_mul_sq hu hq).congr_fun (fun t _ ↦ ?_)
        measurableSet_Ioi
      simp only [Real.rpow_natCast, neg_mul]
    · have h := integral_rpow_mul_exp_neg_mul_rpow two_pos hq hu
      simp only [Real.rpow_natCast, Real.rpow_two, neg_mul] at h
      rw [h, show (((2 * n + 2 * k + 1 : ℕ) : ℝ) + 1) / 2 = ((n + k : ℕ) : ℝ) + 1 by
        push_cast; ring, Real.Gamma_nat_eq_factorial,
        show -(((2 * n + 2 * k + 1 : ℕ) : ℝ) + 1) / 2 = -((n + k + 1 : ℕ) : ℝ) by
          push_cast; ring, Real.rpow_neg hu.le, Real.rpow_natCast]
      ring
  have hFint (k : ℕ) : IntegrableOn (F k) (Ioi 0) := (hmom k).1.const_mul _
  have hval (k : ℕ) : (1 / (2 ^ (n + 2 * k) * k.factorial * (n + k).factorial)) *
      ((n + k).factorial / (2 * u ^ (n + k + 1))) =
      ((2 * u) ^ (n + 1))⁻¹ * ((1 / (4 * u)) ^ k / k.factorial) := by
    have h4 : (4 : ℝ) ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
    rw [div_pow, one_pow, mul_pow 4, mul_pow 2, h4]
    field_simp
    ring
  have hnorm (k : ℕ) : ∫ t in Ioi (0 : ℝ), ‖F k t‖ =
      ((2 * u) ^ (n + 1))⁻¹ * ((1 / (4 * u)) ^ k / k.factorial) := by
    rw [← hval, ← (hmom k).2, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hp : 0 ≤ t ^ (2 * n + 2 * k + 1) * Real.exp (-(u * t ^ 2)) := by positivity
    simp only [hF, norm_mul (_ / _ : ℝ), Real.norm_of_nonneg hp, norm_div, norm_pow, norm_neg,
      norm_one, one_pow]
    rw [Real.norm_of_nonneg (by positivity)]
  have hsum : Summable fun k ↦ ∫ t in Ioi (0 : ℝ), ‖F k t‖ := by
    simp only [hnorm]
    exact (Real.summable_pow_div_factorial _).mul_left _
  have h := hasSum_integral_of_summable_integral_norm hFint hsum
  have hL : ∫ t in Ioi (0 : ℝ), ∑' k, F k t =
      ∫ t in Ioi (0 : ℝ), realBesselJ n t * t ^ (n + 1) * Real.exp (-(u * t ^ 2)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    refine ((((hasSum_realBesselJ_natCast n ht).mul_right (t ^ (n + 1))).mul_right
      (Real.exp (-(u * t ^ 2)))).congr_fun fun k ↦ ?_).tsum_eq
    simp only [hF]
    rw [show 2 * n + 2 * k + 1 = n + 2 * k + (n + 1) by ring, pow_add t (n + 2 * k), div_pow]
    ring
  have hR : HasSum (fun k ↦ ∫ t in Ioi (0 : ℝ), F k t)
      (((2 * u) ^ (n + 1))⁻¹ * Real.exp (-(1 / (4 * u)))) := by
    have he := (NormedSpace.expSeries_div_hasSum_exp (-(1 / (4 * u)) : ℝ)).mul_left
      ((2 * u) ^ (n + 1))⁻¹
    rw [← Real.exp_eq_exp_ℝ] at he
    refine he.congr_fun fun k ↦ ?_
    simp only [hF]
    rw [integral_const_mul, (hmom k).2, neg_pow (1 / (4 * u)), mul_div_assoc,
      mul_left_comm, ← hval]
    ring
  rw [← hL]
  exact h.unique hR

/-- `∫_0^∞ u^q e^{-t² u} du = t^{-(2q+2)} Γ(q+1)` for `q > -1` and `t > 0`. -/
private lemma integral_rpow_mul_exp_neg_sq_mul {q t : ℝ} (hq : -1 < q) (ht : 0 < t) :
    ∫ u in Ioi (0 : ℝ), u ^ q * Real.exp (-(t ^ 2 * u)) =
      t ^ (-(2 * q + 2)) * Real.Gamma (q + 1) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow one_pos hq (pow_pos ht 2)
  simp only [Real.rpow_one, neg_mul, div_one, mul_one] at h
  rw [h, ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
  congr 2
  push_cast; ring

/-- The integrand of the double integral behind Weber's integral: the integral in `u` of
`u^q e^{-t² u}` represents the negative power of `t`. -/
private noncomputable def weberKernel (n : ℕ) (q t u : ℝ) : ℝ :=
  realBesselJ n t * t ^ (n + 1) * (u ^ q * Real.exp (-(t ^ 2 * u)))

/-- The integral of `weberKernel` in `u`, with `q = (n+s)/2`. -/
private lemma integral_weberKernel_snd {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ∫ u in Ioi (0 : ℝ), weberKernel n ((n + s) / 2) t u =
      Real.Gamma ((n + s) / 2 + 1) * (realBesselJ n t * t ^ (-1 - s)) := by
  have hq : -1 < ((n : ℝ) + s) / 2 := by linarith [n.cast_nonneg (α := ℝ)]
  have hprod : t ^ (n + 1) * t ^ (-(2 * (((n : ℝ) + s) / 2) + 2)) = t ^ (-1 - s) := by
    rw [← Real.rpow_natCast t (n + 1), ← Real.rpow_add ht]
    congr 1
    push_cast; ring
  simp only [weberKernel]
  rw [integral_const_mul, integral_rpow_mul_exp_neg_sq_mul hq ht, ← hprod]
  ring

/-- The integral of `weberKernel` in `t`, with `q = (n+s)/2`. -/
private lemma integral_weberKernel_fst (n : ℕ) (s : ℝ) {u : ℝ} (hu : 0 < u) :
    ∫ t in Ioi (0 : ℝ), weberKernel n ((n + s) / 2) t u =
      (2 ^ (n + 1))⁻¹ * (Real.exp (-((1 / 2) ^ 2 / u)) * u ^ ((s - n) / 2 - 1)) := by
  have h1 : ∫ t in Ioi (0 : ℝ), weberKernel n ((n + s) / 2) t u = u ^ (((n : ℝ) + s) / 2) *
      ∫ t in Ioi (0 : ℝ), realBesselJ n t * t ^ (n + 1) * Real.exp (-(u * t ^ 2)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only [weberKernel, mul_comm (t ^ 2) u]
    ring
  have h2 : u ^ (((n : ℝ) + s) / 2) = u ^ ((s - n) / 2 - 1) * u ^ (n + 1) := by
    rw [← Real.rpow_natCast u (n + 1), ← Real.rpow_add hu]
    congr 1
    push_cast; ring
  rw [h1, integral_realBesselJ_mul_exp_neg_sq n hu, h2, mul_pow,
    show (1 / 2 : ℝ) ^ 2 / u = 1 / (4 * u) by ring]
  field_simp

/-- `weberKernel` is integrable on `(0, ∞)²`, so the two integrals can be exchanged. -/
private lemma integrable_weberKernel {n : ℕ} {s : ℝ} (hs : 0 < s) (hsn : s < n) :
    Integrable (Function.uncurry (weberKernel n ((n + s) / 2)))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hq : -1 < ((n : ℝ) + s) / 2 := by linarith [n.cast_nonneg (α := ℝ)]
  have hm : Measurable (Function.uncurry (weberKernel n ((n + s) / 2))) := by
    have := (continuous_realBesselJ_natCast n).measurable
    unfold weberKernel Function.uncurry
    fun_prop
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (ht : 0 < t) ↦ ?_)
    simp only [Function.uncurry_apply_pair, weberKernel]
    refine Integrable.const_mul ?_ _
    refine (integrableOn_rpow_mul_exp_neg_mul_rpow hq one_pos (pow_pos ht 2)).congr_fun
      (fun u _ ↦ ?_) measurableSet_Ioi
    simp only [Real.rpow_one, neg_mul]
  · refine ((integrableOn_realBesselJ_mul_rpow hs hsn).norm.const_mul
        (Real.Gamma (((n : ℝ) + s) / 2 + 1))).congr
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (ht : 0 < t) ↦ ?_))
    have h1 : ∫ u in Ioi (0 : ℝ), ‖weberKernel n ((n + s) / 2) t u‖ =
        ∫ u in Ioi (0 : ℝ), ‖realBesselJ n t * t ^ (n + 1)‖ *
          (u ^ (((n : ℝ) + s) / 2) * Real.exp (-(t ^ 2 * u))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      have hp : 0 ≤ u ^ (((n : ℝ) + s) / 2) * Real.exp (-(t ^ 2 * u)) := by positivity
      simp only [weberKernel, norm_mul (realBesselJ n t * t ^ (n + 1)), Real.norm_of_nonneg hp]
    have h2 : t ^ (n + 1) * t ^ (-(2 * (((n : ℝ) + s) / 2) + 2)) = t ^ (-1 - s) := by
      rw [← Real.rpow_natCast t (n + 1), ← Real.rpow_add ht]
      congr 1
      push_cast; ring
    change Real.Gamma (((n : ℝ) + s) / 2 + 1) * ‖realBesselJ n t * t ^ (-1 - s)‖ =
      ∫ u in Ioi (0 : ℝ), ‖weberKernel n ((n + s) / 2) t u‖
    rw [h1, integral_const_mul, integral_rpow_mul_exp_neg_sq_mul hq ht, ← h2]
    simp only [norm_mul, Real.norm_of_nonneg (pow_nonneg ht.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
    ring

/-- Weber's integral `∫_0^∞ J_n(t) t^{-1-s} dt = 2^{-1-s} Γ((n-s)/2) / Γ((n+s)/2+1)`, `0 < s < n`.
-/
theorem integral_realBesselJ_mul_rpow {n : ℕ} {s : ℝ} (hs : 0 < s) (hsn : s < n) :
    IntegrableOn (fun t ↦ realBesselJ n t * t ^ (-1 - s)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), realBesselJ n t * t ^ (-1 - s) =
        2 ^ (-1 - s) * Real.Gamma ((n - s) / 2) / Real.Gamma ((n + s) / 2 + 1) := by
  refine ⟨integrableOn_realBesselJ_mul_rpow hs hsn, ?_⟩
  have hΓ : 0 < Real.Gamma (((n : ℝ) + s) / 2 + 1) :=
    Real.Gamma_pos_of_pos (by linarith [n.cast_nonneg (α := ℝ)])
  have hswap := integral_integral_swap (integrable_weberKernel hs hsn)
  rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ integral_weberKernel_snd hs ht,
    setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ integral_weberKernel_fst n s hu,
    integral_const_mul, integral_const_mul,
    (integral_exp_neg_sq_div_mul_rpow (c := 1 / 2) (α := (s - n) / 2 - 1) one_half_pos
      (by linarith)).2] at hswap
  have h2 : (1 / 2 : ℝ) ^ (2 * ((s - n) / 2 - 1) + 2) = 2 ^ (-1 - s) * 2 ^ (n + 1) := by
    rw [show 2 * ((s - n) / 2 - 1) + 2 = s - n by ring, one_div, Real.inv_rpow zero_le_two,
      ← Real.rpow_neg zero_le_two, ← Real.rpow_natCast 2 (n + 1), ← Real.rpow_add two_pos]
    congr 1
    push_cast; ring
  rw [h2, show -((s - n) / 2 - 1) - 1 = ((n : ℝ) - s) / 2 by ring] at hswap
  rw [eq_div_iff hΓ.ne', mul_comm, hswap]
  field_simp

/-- The integrand `J_d(2t cos θ) t^{-1-s}` of the double integral behind `J_{d/2}²`: its
integrability and its integral. -/
private lemma integrable_realBesselJ_cos {d : ℕ} {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    Integrable (Function.uncurry fun θ t : ℝ ↦
        realBesselJ d (2 * t * Real.cos θ) * t ^ (-1 - s))
      ((volume.restrict (Ioo 0 (π / 2))).prod (volume.restrict (Ioi 0))) ∧
    ∫ θ in Ioo (0 : ℝ) (π / 2), ∫ t in Ioi (0 : ℝ),
        realBesselJ d (2 * t * Real.cos θ) * t ^ (-1 - s) =
      (∫ θ in Ioo (0 : ℝ) (π / 2), (2 * Real.cos θ) ^ s) *
        ∫ r in Ioi (0 : ℝ), realBesselJ d r * r ^ (-1 - s) := by
  have hcpos {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) : 0 < 2 * Real.cos θ :=
    mul_pos two_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
  -- the substitution `r = c t`
  have hsub (g : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
      ∫ t in Ioi (0 : ℝ), g (c * t) * t ^ (-1 - s) =
        c ^ s * ∫ r in Ioi (0 : ℝ), g r * r ^ (-1 - s) := by
    have h := integral_comp_mul_left_Ioi (fun r ↦ g r * r ^ (-1 - s)) 0 hc
    rw [mul_zero, smul_eq_mul] at h
    have h1 : ∫ t in Ioi (0 : ℝ), g (c * t) * (c * t) ^ (-1 - s) =
        c ^ (-1 - s) * ∫ t in Ioi (0 : ℝ), g (c * t) * t ^ (-1 - s) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      simp only [Real.mul_rpow hc.le ht.le]
      ring
    have h2 : c ^ (-1 - s) = (c ^ s)⁻¹ * c⁻¹ := by
      rw [← Real.rpow_neg hc.le, ← Real.rpow_neg_one, ← Real.rpow_add hc]
      congr 1
      ring
    rw [h1, h2, mul_comm (c ^ s)⁻¹, mul_assoc] at h
    have h3 := mul_left_cancel₀ (inv_ne_zero hc.ne') h
    rw [← h3, mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hc s).ne']
  have hint := integrableOn_realBesselJ_mul_rpow hs hsd
  have hm : Measurable (Function.uncurry fun θ t : ℝ ↦
      realBesselJ d (2 * t * Real.cos θ) * t ^ (-1 - s)) := by
    have := (continuous_realBesselJ_natCast d).measurable
    simp only [Function.uncurry_def]
    fun_prop
  constructor
  · refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun θ hθ ↦ ?_)
      have h := (integrableOn_Ioi_comp_mul_left_iff (fun r ↦ realBesselJ d r * r ^ (-1 - s)) 0
        (hcpos hθ)).2 (by rwa [mul_zero])
      refine (IntegrableOn.congr_fun (h.const_mul ((2 * Real.cos θ) ^ (1 + s)))
        (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi :)
      have h2 : (2 * Real.cos θ) ^ (1 + s) * (2 * Real.cos θ) ^ (-1 - s) = 1 := by
        rw [← Real.rpow_add (hcpos hθ), show 1 + s + (-1 - s) = 0 by ring, Real.rpow_zero]
      simp only [Function.uncurry_apply_pair]
      rw [Real.mul_rpow (hcpos hθ).le ht.le, mul_right_comm 2 t]
      linear_combination (realBesselJ d (2 * Real.cos θ * t) * t ^ (-1 - s)) * h2
    · have hcont : Continuous fun θ ↦ (2 * Real.cos θ) ^ s *
          ∫ r in Ioi (0 : ℝ), ‖realBesselJ d r‖ * r ^ (-1 - s) :=
        ((Real.continuous_rpow_const hs.le).comp (by fun_prop)).mul continuous_const
      refine ((hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self).congr
        ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun θ hθ ↦ ?_))
      change (2 * Real.cos θ) ^ s * ∫ r in Ioi (0 : ℝ), ‖realBesselJ d r‖ * r ^ (-1 - s) =
        ∫ t in Ioi (0 : ℝ), ‖realBesselJ d (2 * t * Real.cos θ) * t ^ (-1 - s)‖
      rw [← hsub (fun r ↦ ‖realBesselJ d r‖) (hcpos hθ)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      simp only [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), mul_right_comm 2 t]
  · rw [← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    simp only [mul_right_comm 2 _ (Real.cos θ)]
    exact hsub (realBesselJ d) (hcpos hθ)

/-- Neumann's formula, divided by `t^{1+s}`. -/
private lemma realBesselJ_sq_div_eq (d : ℕ) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    realBesselJ ((d : ℝ) / 2) t ^ 2 / t ^ (1 + s) =
      2 / π * ∫ θ in Ioo (0 : ℝ) (π / 2),
        realBesselJ d (2 * t * Real.cos θ) * t ^ (-1 - s) := by
  rw [realBesselJ_half_sq d ht, integral_mul_const, show -1 - s = -(1 + s) by ring,
    Real.rpow_neg ht.le]
  ring

/-- `J_{d/2}(t)² t^{-1-s}` is integrable on `(0, ∞)` for `0 < s < d`. -/
theorem integrableOn_realBesselJ_sq {d : ℕ} {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    IntegrableOn (fun t ↦ realBesselJ ((d : ℝ) / 2) t ^ 2 / t ^ (1 + s)) (Ioi 0) := by
  have h := (integrable_realBesselJ_cos hs hsd).1.integral_prod_right.const_mul (2 / π)
  refine IntegrableOn.congr_fun h (fun t ht ↦ ?_) measurableSet_Ioi
  exact (realBesselJ_sq_div_eq d s ht).symm

/-- **Proposition 3**, second part: the value of the integral with Gamma functions. -/
theorem integral_realBesselJ_sq {d : ℕ} {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∫ t in Ioi (0 : ℝ), realBesselJ ((d : ℝ) / 2) t ^ 2 / t ^ (1 + s) =
      Real.Gamma ((d - s) / 2) * Real.Gamma (d + 1) * Real.Gamma ((s + 1) / 2) /
        (2 ^ (d + 1) * Real.Gamma ((d : ℝ) / 2 + 1) * Real.Gamma (s / 2 + 1) *
          Real.Gamma ((d + s) / 2 + 1) * Real.Gamma (((d : ℝ) + 1) / 2)) := by
  obtain ⟨hint, hval⟩ := integrable_realBesselJ_cos hs hsd
  have hcos : ∫ θ in Ioo (0 : ℝ) (π / 2), (2 * Real.cos θ) ^ s =
      2 ^ s * (√π / 2 * Real.Gamma ((s + 1) / 2) / Real.Gamma (s / 2 + 1)) := by
    rw [← integral_cos_rpow_Ioo (by linarith), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    exact Real.mul_rpow zero_le_two
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩)
  rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ realBesselJ_sq_div_eq d s ht,
    integral_const_mul, ← integral_integral_swap hint, hval, hcos,
    (integral_realBesselJ_mul_rpow hs hsd).2]
  have hΓ1 : Real.Gamma (((d : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hΓ : Real.Gamma (d + 1) =
      Real.Gamma (((d : ℝ) + 1) / 2) * Real.Gamma ((d : ℝ) / 2 + 1) * 2 ^ d / √π := by
    rw [Gamma_half_mul_Gamma_half_add_one, Real.Gamma_nat_eq_factorial]
    field_simp
  have hπ : √π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  have h2 : (2 : ℝ) ^ (-1 - s) = (2 ^ s)⁻¹ / 2 := by
    rw [show -1 - s = -s - 1 by ring, Real.rpow_sub two_pos, Real.rpow_neg zero_le_two,
      Real.rpow_one]
  have h2s : (2 : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos two_pos s).ne'
  rw [hΓ, h2, pow_succ]
  field_simp
  rw [hπ]

/-- The real hypergeometric function `₂F₁` is the restriction of the complex one. -/
private lemma ofReal_ordinaryHypergeometric (a b c x : ℝ) :
    ((ordinaryHypergeometric a b c x : ℝ) : ℂ) =
      ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) := by
  have h (y : ℝ) (n : ℕ) : (((ascPochhammer ℝ n).eval y : ℝ) : ℂ) =
      (ascPochhammer ℂ n).eval (y : ℂ) := by
    rw [ascPochhammer_eval₂ Complex.ofRealHom]
    exact (Polynomial.eval₂_at_apply Complex.ofRealHom y).symm
  simp only [ordinaryHypergeometric_eq_tsum, Complex.ofReal_tsum]
  exact tsum_congr fun n ↦ by simp [h]

/-- **Proposition 3**, second part: the value of the integral with `₂F₁((d-s)/2, (d+1)/2; d+1; 1)`.
-/
theorem integral_realBesselJ_sq_eq_hypergeometric {d : ℕ} {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∫ t in Ioi (0 : ℝ), realBesselJ ((d : ℝ) / 2) t ^ 2 / t ^ (1 + s) =
      Real.Gamma ((d - s) / 2) /
          (2 ^ (d + 1) * Real.Gamma ((d : ℝ) / 2 + 1) * Real.Gamma (s / 2 + 1)) *
        ordinaryHypergeometric (((d : ℝ) - s) / 2) (((d : ℝ) + 1) / 2) ((d : ℝ) + 1) (1 : ℝ) := by
  have hgauss : ordinaryHypergeometric (((d : ℝ) - s) / 2) (((d : ℝ) + 1) / 2) ((d : ℝ) + 1)
      (1 : ℝ) = Real.Gamma (d + 1) * Real.Gamma ((s + 1) / 2) /
        (Real.Gamma ((d + s) / 2 + 1) * Real.Gamma (((d : ℝ) + 1) / 2)) := by
    apply Complex.ofReal_injective
    have hc : ∀ k : ℕ, (((d : ℝ) + 1 : ℝ) : ℂ) ≠ -k := fun k h ↦ by
      have h' : (d : ℝ) + 1 = -k := by exact_mod_cast h
      linarith [d.cast_nonneg (α := ℝ), k.cast_nonneg (α := ℝ)]
    rw [ofReal_ordinaryHypergeometric, Complex.ofReal_one,
      Complex.ordinaryHypergeometric_one hc (by
      simp only [← Complex.ofReal_sub, Complex.ofReal_re]; linarith)]
    simp only [← Complex.ofReal_sub, Complex.Gamma_ofReal]
    rw [show (d : ℝ) + 1 - (d - s) / 2 - (d + 1) / 2 = (s + 1) / 2 by ring,
      show (d : ℝ) + 1 - (d - s) / 2 = (d + s) / 2 + 1 by ring,
      show (d : ℝ) + 1 - (d + 1) / 2 = (d + 1) / 2 by ring]
    push_cast
    ring
  rw [integral_realBesselJ_sq hs hsd, hgauss]
  ring

end PeriodicRiesz
