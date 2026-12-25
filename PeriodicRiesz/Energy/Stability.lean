/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Potential.Epstein
import TauCeti.Algebra.Module.ZLattice.Summable

/-!
# Stability of the periodic Riesz energy under linear maps

Formula (1) writes `F_{s,Λ}` as the sum of a short range part, with the function `near` of the
lengths `|x + v|`, `v ∈ Λ`, and a long range part, with the function `far` of the lengths `|w|`,
`w ∈ Λ^*`. Both functions are nonnegative and nonincreasing, so a linear map that is close to an
isometry changes the energy of a configuration by little: `energy_map_le`. This is step C of
`blueprint/M09_SecondOrder.md`.
-/

public section

open MeasureTheory Metric Set Filter Module Topology
open scoped Real

namespace PeriodicRiesz

variable {d : ℕ} {s : ℝ}

/-! ### The two radial functions -/

/-- The function `nearTerm s` for real `s`, with real values. -/
@[expose] noncomputable def near (s r : ℝ) : ℝ :=
  ∫ t in Ioi (1 : ℝ), Real.exp (-(r ^ 2 * t)) * (t ^ (s / 2 - 1) / Real.Gamma (s / 2))

/-- The function `farTerm d s` for real `s`, with real values. -/
@[expose] noncomputable def far (d : ℕ) (s r : ℝ) : ℝ :=
  ∫ t in Ioc (0 : ℝ) 1, (π / t) ^ ((d : ℝ) / 2) * Real.exp (-(π ^ 2 * r ^ 2 / t)) *
    (t ^ (s / 2 - 1) / Real.Gamma (s / 2))

theorem nearTerm_eq_near (s r : ℝ) : nearTerm s r = near s r := nearTerm_ofReal s r

theorem farTerm_eq_far (d : ℕ) (s r : ℝ) : farTerm d s r = far d s r := farTerm_ofReal d s r

theorem near_nonneg (hs : 0 < s) (r : ℝ) : 0 ≤ near s r := by
  have := Real.Gamma_pos_of_pos (half_pos hs)
  refine setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
  have : (0 : ℝ) < t := zero_lt_one.trans ht
  positivity

theorem far_nonneg (hs : 0 < s) (r : ℝ) : 0 ≤ far d s r := by
  have := Real.Gamma_pos_of_pos (half_pos hs)
  refine setIntegral_nonneg measurableSet_Ioc fun t ht ↦ ?_
  have : (0 : ℝ) < t := ht.1
  positivity

private lemma near_eq (s r : ℝ) : near s r =
    (∫ t in Ioi (1 : ℝ), Real.exp (-(r ^ 2 * t)) * t ^ (s / 2 - 1)) / Real.Gamma (s / 2) := by
  simp only [near, ← mul_div_assoc, integral_div]

private lemma far_eq (d : ℕ) (s r : ℝ) : far d s r =
    (∫ t in Ioc (0 : ℝ) 1, (π / t) ^ ((d : ℝ) / 2) * Real.exp (-(π ^ 2 * r ^ 2 / t)) *
      t ^ (s / 2 - 1)) / Real.Gamma (s / 2) := by
  simp only [far, ← mul_div_assoc, integral_div]

/-- The function `near` is nonincreasing. -/
theorem near_anti (hs : 0 < s) {r r' : ℝ} (hr : 0 < r) (h : r ≤ r') : near s r' ≤ near s r := by
  have := Real.Gamma_pos_of_pos (half_pos hs)
  rw [near_eq, near_eq]
  gcongr ?_ / _
  refine setIntegral_mono_on (integrableOn_exp_neg_sq_mul_rpow_Ioi (hr.trans_le h).ne' _)
    (integrableOn_exp_neg_sq_mul_rpow_Ioi hr.ne' _) measurableSet_Ioi fun t ht ↦ ?_
  have : (0 : ℝ) < t := zero_lt_one.trans ht
  gcongr

/-- The function `far` is nonincreasing. -/
theorem far_anti (hs : 0 < s) {r r' : ℝ} (hr : 0 < r) (h : r ≤ r') : far d s r' ≤ far d s r := by
  have := Real.Gamma_pos_of_pos (half_pos hs)
  rw [far_eq, far_eq]
  gcongr ?_ / _
  refine setIntegral_mono_on (integrableOn_farIntegrand d (hr.trans_le h).ne' _)
    (integrableOn_farIntegrand d hr.ne' _) measurableSet_Ioc fun t ht ↦ ?_
  have : (0 : ℝ) < t := ht.1
  gcongr

/-- Change of variable: `near(r/c) = c^s ∫_{c⁻²}^∞ e^{-r²u} u^{s/2-1} du / Γ(s/2)`. -/
private lemma near_div {c : ℝ} (hc : 0 < c) (r : ℝ) : near s (r / c) =
    c ^ s * (∫ u in Ioi ((c ^ 2)⁻¹), Real.exp (-(r ^ 2 * u)) * u ^ (s / 2 - 1)) /
      Real.Gamma (s / 2) := by
  have hc2 : 0 < c ^ 2 := by positivity
  have h := integral_comp_mul_left_Ioi
    (fun t ↦ Real.exp (-((r / c) ^ 2 * t)) * t ^ (s / 2 - 1)) ((c ^ 2)⁻¹) hc2
  rw [mul_inv_cancel₀ hc2.ne', smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hc2.ne'] at h
  have h2 : ∫ u in Ioi ((c ^ 2)⁻¹), Real.exp (-((r / c) ^ 2 * (c ^ 2 * u))) *
      (c ^ 2 * u) ^ (s / 2 - 1) = (c ^ 2) ^ (s / 2 - 1) *
        ∫ u in Ioi ((c ^ 2)⁻¹), Real.exp (-(r ^ 2 * u)) * u ^ (s / 2 - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu0 : 0 < u := (inv_pos.2 hc2).trans hu
    rw [Real.mul_rpow hc2.le hu0.le, show (r / c) ^ 2 * (c ^ 2 * u) = r ^ 2 * u by field_simp]
    ring
  have h3 : c ^ 2 * (c ^ 2) ^ (s / 2 - 1) = c ^ s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le, ← Real.rpow_add hc]
    congr 1
    push_cast
    ring
  rw [near_eq, ← h, h2, ← mul_assoc, h3]

private lemma integrableOn_Ioi {r : ℝ} (hr : r ≠ 0) {a : ℝ} (ha : 0 < a) (p : ℝ) :
    IntegrableOn (fun u ↦ Real.exp (-(r ^ 2 * u)) * u ^ p) (Ioi a) := by
  refine IntegrableOn.mono_set (t := Icc a 1 ∪ Ioi 1) (IntegrableOn.union ?_
    (integrableOn_exp_neg_sq_mul_rpow_Ioi hr p)) fun u hu ↦ ?_
  · refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
    exact (Continuous.continuousOn (by fun_prop)).mul
      (continuousOn_id.rpow_const fun u hu ↦ .inl (ha.trans_le hu.1).ne')
  · exact (le_or_gt u 1).imp (fun h ↦ ⟨(mem_Ioi.1 hu).le, h⟩) id

/-- `near(r/λ) ≤ λ^s near(r) + K (λ² - 1) near(r/2)` for `1 ≤ λ ≤ √2`: the short range part is
stable when the lengths become shorter by a factor near `1`. -/
theorem exists_near_div_le (hs : 0 < s) : ∃ K : ℝ, 0 ≤ K ∧ ∀ r l : ℝ, 0 < r → 1 ≤ l → l ^ 2 ≤ 2 →
    near s (r / l) ≤ l ^ s * near s r + K * (l ^ 2 - 1) * near s (r / 2) := by
  set p : ℝ := s / 2 - 1
  have := Real.Gamma_pos_of_pos (half_pos hs)
  set c₁ : ℝ := 1 + (1 / 2 : ℝ) ^ p
  set c₂ : ℝ := min ((1 / 4 : ℝ) ^ p) ((1 / 2 : ℝ) ^ p)
  have hc₁0 : 0 < c₁ := by positivity
  have hc₂0 : 0 < c₂ := by positivity
  refine ⟨4 * c₁ / c₂, by positivity, fun r l hr hl hl2 ↦ ?_⟩
  have hl0 : 0 < l := by linarith
  have hl2' : 1 ≤ l ^ 2 := one_le_pow₀ hl
  have ha : 1 / 2 ≤ (l ^ 2)⁻¹ := by
    rw [one_div]
    exact inv_anti₀ (by positivity) hl2
  have ha1 : (l ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl2'
  have ha0 : 0 < (l ^ 2)⁻¹ := by positivity
  set g : ℝ → ℝ := fun u ↦ Real.exp (-(r ^ 2 * u)) * u ^ p with hg
  have hgint {a : ℝ} (ha : 0 < a) : IntegrableOn g (Ioi a) := integrableOn_Ioi hr.ne' ha p
  -- the integral over `[λ⁻², 1]`
  have h1 : ∫ u in Ioc ((l ^ 2)⁻¹) 1, g u ≤ (l ^ 2 - 1) * (c₁ * Real.exp (-(r ^ 2 / 2))) := by
    have hle : ∀ u ∈ Ioc ((l ^ 2)⁻¹) 1, g u ≤ c₁ * Real.exp (-(r ^ 2 / 2)) := by
      intro u hu
      have hu2 : 1 / 2 ≤ u := ha.trans hu.1.le
      have hu0 : 0 < u := by linarith
      have h3 : u ^ p ≤ c₁ := by
        rcases le_total 0 p with h | h
        · have := Real.rpow_le_one hu0.le hu.2 h
          have : (0 : ℝ) < (1 / 2) ^ p := by positivity
          linarith
        · have := Real.rpow_le_rpow_of_nonpos (by norm_num) hu2 h
          linarith
      calc g u ≤ Real.exp (-(r ^ 2 / 2)) * c₁ := by
            refine mul_le_mul (Real.exp_le_exp.2 ?_) h3 (by positivity) (Real.exp_pos _).le
            nlinarith [sq_nonneg r]
        _ = _ := mul_comm _ _
    calc ∫ u in Ioc ((l ^ 2)⁻¹) 1, g u
        ≤ ∫ _ in Ioc ((l ^ 2)⁻¹) 1, c₁ * Real.exp (-(r ^ 2 / 2)) :=
          setIntegral_mono_on ((hgint ha0).mono_set Ioc_subset_Ioi_self)
            (integrableOn_const (by simp)) measurableSet_Ioc hle
      _ = (1 - (l ^ 2)⁻¹) * (c₁ * Real.exp (-(r ^ 2 / 2))) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith)]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h4 : (1 - (l ^ 2)⁻¹) = (l ^ 2 - 1) * (l ^ 2)⁻¹ := by field_simp
          rw [h4]
          exact mul_le_of_le_one_right (by linarith) ha1
  -- the integral over `[1/4, 1/2]`
  have h2 : c₂ / 4 * Real.exp (-(r ^ 2 / 2)) ≤ ∫ u in Ioi ((2 ^ 2 : ℝ)⁻¹), g u := by
    have hle : ∀ u ∈ Ioc (1 / 4 : ℝ) (1 / 2), c₂ * Real.exp (-(r ^ 2 / 2)) ≤ g u := by
      intro u hu
      have hu0 : 0 < u := by linarith [hu.1]
      have h3 : c₂ ≤ u ^ p := by
        rcases le_total 0 p with h | h
        · exact (min_le_left _ _).trans (Real.rpow_le_rpow (by norm_num) hu.1.le h)
        · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hu0 hu.2 h)
      calc c₂ * Real.exp (-(r ^ 2 / 2)) = Real.exp (-(r ^ 2 / 2)) * c₂ := mul_comm _ _
        _ ≤ g u := by
            refine mul_le_mul (Real.exp_le_exp.2 ?_) h3 hc₂0.le (Real.exp_pos _).le
            nlinarith [sq_nonneg r, hu.2]
    calc c₂ / 4 * Real.exp (-(r ^ 2 / 2))
        = ∫ _ in Ioc (1 / 4 : ℝ) (1 / 2), c₂ * Real.exp (-(r ^ 2 / 2)) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by norm_num)]
          ring
      _ ≤ ∫ u in Ioc (1 / 4 : ℝ) (1 / 2), g u :=
          setIntegral_mono_on (integrableOn_const (by simp))
            ((hgint (by norm_num : (0 : ℝ) < 1 / 4)).mono_set Ioc_subset_Ioi_self)
            measurableSet_Ioc hle
      _ ≤ _ := by
          refine setIntegral_mono_set (hgint (by norm_num)) ?_ (Eventually.of_forall ?_)
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu ↦ ?_)
            have : (0 : ℝ) < u := lt_trans (by norm_num) (mem_Ioi.1 hu)
            simp only [hg, Pi.zero_apply]
            positivity
          · intro u hu
            exact lt_of_eq_of_lt (by norm_num) hu.1
  have hsplit : ∫ u in Ioi ((l ^ 2)⁻¹), g u =
      (∫ u in Ioc ((l ^ 2)⁻¹) 1, g u) + ∫ u in Ioi (1 : ℝ), g u := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((hgint ha0).mono_set Ioc_subset_Ioi_self) (hgint one_pos), Ioc_union_Ioi_eq_Ioi ha1]
  have hls : l ^ s ≤ 2 ^ s := Real.rpow_le_rpow hl0.le (by nlinarith) hs.le
  rw [near_div hl0, near_div (by norm_num : (0 : ℝ) < 2), near_eq, hsplit]
  set I := ∫ u in Ioi (1 : ℝ), g u
  set J := ∫ u in Ioi ((2 ^ 2 : ℝ)⁻¹), g u
  set e := Real.exp (-(r ^ 2 / 2))
  have h7 : (0 : ℝ) < 2 ^ s := by positivity
  have he0 : 0 < e := Real.exp_pos _
  have : 0 ≤ l ^ 2 - 1 := by linarith
  have h8 : l ^ s * ∫ u in Ioc ((l ^ 2)⁻¹) 1, g u ≤
      4 * c₁ / c₂ * (l ^ 2 - 1) * (2 ^ s * J) :=
    calc l ^ s * ∫ u in Ioc ((l ^ 2)⁻¹) 1, g u ≤ 2 ^ s * ((l ^ 2 - 1) * (c₁ * e)) :=
          mul_le_mul hls h1 (setIntegral_nonneg measurableSet_Ioc fun u hu ↦
            mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (ha0.trans hu.1).le _)) h7.le
      _ = 4 * c₁ / c₂ * (l ^ 2 - 1) * (2 ^ s * (c₂ / 4 * e)) := by field_simp
      _ ≤ _ := by gcongr
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  gcongr
  rw [mul_add, add_comm]
  gcongr

/-! ### The short range part and the long range part -/

/-- The number `b_Λ = |Λ|⁻¹ ∑_{w ∈ Λ^* \ {0}} far(|w|)`, the long range part of `F_{s,Λ}` at `0`. -/
@[expose] noncomputable def farMean (Λ : Submodule ℤ (Euc d)) (s : ℝ) : ℝ :=
  (ZLattice.covolume Λ)⁻¹ * ∑' w : {w : dualLattice Λ // w ≠ 0}, far d s ‖(w : Euc d)‖

/-- The short range part of the energy. -/
noncomputable def nearEnergy {n : ℕ} (Λ : Submodule ℤ (Euc d)) (s : ℝ) (ω : Fin n → Euc d) : ℝ :=
  ∑ k, ∑ j with j ≠ k, ∑' v : Λ, near s ‖ω k - ω j + v‖

/-- The square of the modulus of the exponential sum, `|∑_j e^{2πi⟨x_j, w⟩}|²`. -/
noncomputable def structureFactor {n : ℕ} (ω : Fin n → Euc d) (w : Euc d) : ℝ :=
  ∑ k, ∑ j, Real.cos (2 * π * inner ℝ (ω k - ω j) w)

/-- The long range part of the energy, with the terms `k = j`. -/
noncomputable def farEnergy {n : ℕ} (Λ : Submodule ℤ (Euc d)) (s : ℝ) (ω : Fin n → Euc d) : ℝ :=
  (ZLattice.covolume Λ)⁻¹ *
    ∑' w : {w : dualLattice Λ // w ≠ 0}, structureFactor ω w * far d s ‖(w : Euc d)‖

theorem structureFactor_nonneg {n : ℕ} (ω : Fin n → Euc d) (w : Euc d) :
    0 ≤ structureFactor ω w := by
  have h : structureFactor ω w = (∑ k, Real.cos (2 * π * inner ℝ (ω k) w)) ^ 2 +
      (∑ k, Real.sin (2 * π * inner ℝ (ω k) w)) ^ 2 := by
    simp only [structureFactor, inner_sub_left, mul_sub, Real.cos_sub, Finset.sum_add_distrib, sq,
      Finset.sum_mul_sum]
  rw [h]
  positivity

section Lattice

variable (Λ : Submodule ℤ (Euc d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

omit [IsZLattice ℝ Λ] in
theorem summable_near (s : ℝ) (x : Euc d) : Summable fun v : Λ ↦ near s ‖x + v‖ := by
  refine (Complex.summable_ofReal (f := fun v : Λ ↦ near s ‖x + v‖)).1 ?_
  simpa only [nearTerm_eq_near] using (summable_norm_nearTerm Λ (s : ℂ) x).of_norm

omit [IsZLattice ℝ Λ] in
theorem summable_near_half (s : ℝ) (x : Euc d) :
    Summable fun v : Λ ↦ near s (‖x + v‖ / 2) := by
  refine (Complex.summable_ofReal (f := fun v : Λ ↦ near s (‖x + v‖ / 2))).1 ?_
  have h : Summable fun v : Λ ↦ Real.exp (-((‖x + v‖ / 2) ^ 2) / 2) := by
    refine (ZLattice.summable_exp_neg_mul_norm_add_sq Λ (c := 1 / 8) (by norm_num) x).congr
      fun v ↦ ?_
    congr 1
    ring
  simpa only [nearTerm_eq_near] using (summable_norm_nearTerm_of_summable h (s : ℂ)).of_norm

theorem summable_far (s : ℝ) :
    Summable fun w : {w : dualLattice Λ // w ≠ 0} ↦ far d s ‖(w : Euc d)‖ := by
  refine (Complex.summable_ofReal (f := fun w : {w : dualLattice Λ // w ≠ 0} ↦
    far d s ‖(w : Euc d)‖)).1 ?_
  simpa only [farTerm_eq_far] using (summable_norm_farTerm Λ (s : ℂ)).of_norm

theorem farMean_nonneg (hs : 0 < s) : 0 ≤ farMean Λ s :=
  mul_nonneg (inv_nonneg.2 (ZLattice.covolume_pos Λ).le) (tsum_nonneg fun _ ↦ far_nonneg hs _)

private lemma summable_cos_mul_far (hs : 0 < s) (x : Euc d) :
    Summable fun w : {w : dualLattice Λ // w ≠ 0} ↦
      Real.cos (2 * π * inner ℝ x (w : Euc d)) * far d s ‖(w : Euc d)‖ := by
  refine .of_norm_bounded (summable_far Λ s) fun w ↦ ?_
  rw [norm_mul, Real.norm_of_nonneg (far_nonneg hs _)]
  exact mul_le_of_le_one_left (far_nonneg hs _) (Real.abs_cos_le_one _)

private lemma summable_structureFactor_mul_far (hs : 0 < s) {n : ℕ} (ω : Fin n → Euc d) :
    Summable fun w : {w : dualLattice Λ // w ≠ 0} ↦
      structureFactor ω w * far d s ‖(w : Euc d)‖ := by
  simp only [structureFactor, Finset.sum_mul]
  exact summable_sum fun k _ ↦ summable_sum fun j _ ↦ summable_cos_mul_far Λ hs _

/-- Formula (1) for real `s`, with real terms. -/
theorem re_periodicRiesz_eq (s : ℝ) (x : Euc d) :
    (periodicRiesz Λ s x).re = ∑' v : Λ, near s ‖x + v‖ + (ZLattice.covolume Λ)⁻¹ *
      ∑' w : {w : dualLattice Λ // w ≠ 0},
        Real.cos (2 * π * inner ℝ x (w : Euc d)) * far d s ‖(w : Euc d)‖ := by
  have h1 : ∑' v : Λ, nearTerm s ‖x + v‖ = ((∑' v : Λ, near s ‖x + v‖ : ℝ) : ℂ) := by
    simp only [nearTerm_eq_near, Complex.ofReal_tsum]
  rw [periodicRiesz, h1, Complex.add_re, Complex.ofReal_re, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul, Complex.re_tsum (summable_norm_exp_mul_farTerm Λ (s : ℂ) x).of_norm]
  congr 3 with w
  rw [farTerm_eq_far, Complex.re_mul_ofReal, show 2 * (π : ℂ) * Complex.I *
    (inner ℝ x (w : Euc d) : ℝ) = ((2 * π * inner ℝ x (w : Euc d) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_re]

/-- The energy is the sum of the short range part and the long range part, up to the terms `k = j`
of the latter. -/
theorem energy_eq (hs : 0 < s) {n : ℕ} (ω : Fin n → Euc d) :
    energy Λ s ω = nearEnergy Λ s ω + farEnergy Λ s ω - n * farMean Λ s := by
  set c := (ZLattice.covolume Λ)⁻¹
  set f : Euc d → ℝ := fun x ↦ c * ∑' w : {w : dualLattice Λ // w ≠ 0},
        Real.cos (2 * π * inner ℝ x (w : Euc d)) * far d s ‖(w : Euc d)‖ with hf
  have h1 : farEnergy Λ s ω = ∑ k, ∑ j, f (ω k - ω j) := by
    simp only [farEnergy, structureFactor, Finset.sum_mul, hf, ← Finset.mul_sum]
    rw [Summable.tsum_finsetSum fun k _ ↦ summable_sum fun j _ ↦ summable_cos_mul_far Λ hs _]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦
      Summable.tsum_finsetSum fun j _ ↦ summable_cos_mul_far Λ hs _
  have h2 : ∀ k, ∑ j, f (ω k - ω j) = (∑ j with j ≠ k, f (ω k - ω j)) + farMean Λ s := by
    intro k
    rw [Finset.filter_ne', ← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    simp [hf, farMean, c]
  rw [h1, Finset.sum_congr rfl fun k _ ↦ h2 k, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← add_assoc, add_sub_cancel_right,
    nearEnergy, ← Finset.sum_add_distrib, energy]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ re_periodicRiesz_eq Λ s _

omit [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
theorem nearEnergy_nonneg (hs : 0 < s) {n : ℕ} (ω : Fin n → Euc d) : 0 ≤ nearEnergy Λ s ω :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ near_nonneg hs _

theorem farEnergy_nonneg (hs : 0 < s) {n : ℕ} (ω : Fin n → Euc d) : 0 ≤ farEnergy Λ s ω :=
  mul_nonneg (inv_nonneg.2 (ZLattice.covolume_pos Λ).le) (tsum_nonneg fun _ ↦
    mul_nonneg (structureFactor_nonneg _ _) (far_nonneg hs _))

/-- The energy is bounded below by `-n b_Λ`. -/
theorem neg_mul_farMean_le_energy (hs : 0 < s) {n : ℕ} (ω : Fin n → Euc d) :
    -(n * farMean Λ s) ≤ energy Λ s ω := by
  rw [energy_eq Λ hs]
  linarith [nearEnergy_nonneg Λ hs ω, farEnergy_nonneg Λ hs ω]

end Lattice

/-! ### Linear maps between lattices -/

section Map

variable {Λ Λ' : Submodule ℤ (Euc d)}

/-- The bijection between two lattices given by a linear map. -/
@[expose] def mapEquiv (A : Euc d ≃ₗ[ℝ] Euc d) (hA : ∀ x, A x ∈ Λ' ↔ x ∈ Λ) : Λ ≃ Λ' where
  toFun v := ⟨A v, (hA _).2 v.property⟩
  invFun v := ⟨A.symm v, (hA _).1 (by simp)⟩
  left_inv v := by simp
  right_inv v := by simp

/-- The adjoint map is a bijection from `Λ'^* \ {0}` onto `Λ^* \ {0}`. -/
private lemma exists_dualEquiv (A : Euc d ≃ₗ[ℝ] Euc d) (hA : ∀ x, A x ∈ Λ' ↔ x ∈ Λ) :
    ∃ e : {w : dualLattice Λ' // w ≠ 0} ≃ {w : dualLattice Λ // w ≠ 0}, ∀ w,
      ((e w : dualLattice Λ) : Euc d) = LinearMap.adjoint (A : Euc d →ₗ[ℝ] Euc d) (w : Euc d) := by
  set B := LinearMap.adjoint (A : Euc d →ₗ[ℝ] Euc d)
  set B' := LinearMap.adjoint (A.symm : Euc d →ₗ[ℝ] Euc d)
  have h1 : ∀ x, B (B' x) = x := fun x ↦ by
    refine ext_inner_right ℝ fun y ↦ ?_
    simp [B, B', LinearMap.adjoint_inner_left]
  have h2 : ∀ x, B' (B x) = x := fun x ↦ by
    refine ext_inner_right ℝ fun y ↦ ?_
    simp [B, B', LinearMap.adjoint_inner_left]
  have hB : ∀ w ∈ dualLattice Λ', B w ∈ dualLattice Λ := fun w hw v hv ↦ by
    obtain ⟨m, hm⟩ := hw (A v) ((hA v).2 hv)
    exact ⟨m, by rw [← hm, LinearMap.adjoint_inner_left]; rfl⟩
  have hB' : ∀ w ∈ dualLattice Λ, B' w ∈ dualLattice Λ' := fun w hw v hv ↦ by
    obtain ⟨m, hm⟩ := hw (A.symm v) ((hA _).1 (by simpa using hv))
    exact ⟨m, by rw [← hm, LinearMap.adjoint_inner_left]; rfl⟩
  refine ⟨⟨fun w ↦ ⟨⟨B w, hB _ w.val.property⟩, fun h ↦ w.property (Subtype.ext ?_)⟩,
    fun w ↦ ⟨⟨B' w, hB' _ w.val.property⟩, fun h ↦ w.property (Subtype.ext ?_)⟩,
    fun w ↦ Subtype.ext (Subtype.ext (h2 _)), fun w ↦ Subtype.ext (Subtype.ext (h1 _))⟩,
    fun _ ↦ rfl⟩
  · have h3 : B w = 0 := congrArg Subtype.val h
    rw [← h2 w, h3, map_zero, ZeroMemClass.coe_zero]
  · have h3 : B' w = 0 := congrArg Subtype.val h
    rw [← h1 w, h3, map_zero, ZeroMemClass.coe_zero]

variable [DiscreteTopology Λ] [IsZLattice ℝ Λ] [DiscreteTopology Λ'] [IsZLattice ℝ Λ']

omit [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
/-- The short range part of the energy for the lattice `Λ / 2`. -/
theorem nearEnergy_half {Λh : Submodule ℤ (Euc d)} (hh : ∀ x, (1 / 2 : ℝ) • x ∈ Λh ↔ x ∈ Λ) {n : ℕ}
    (ω : Fin n → Euc d) : nearEnergy Λh s (fun j ↦ (1 / 2 : ℝ) • ω j) =
      ∑ k, ∑ j with j ≠ k, ∑' v : Λ, near s (‖ω k - ω j + v‖ / 2) := by
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h2 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  rw [← (mapEquiv (LinearEquiv.smulOfNeZero ℝ (Euc d) (1 / 2 : ℝ) h2) hh).tsum_eq]
  refine tsum_congr fun v ↦ ?_
  change near s ‖(1 / 2 : ℝ) • ω k - (1 / 2 : ℝ) • ω j + (1 / 2 : ℝ) • (v : Euc d)‖ = _
  rw [← smul_sub, ← smul_add, norm_smul]
  congr 1
  norm_num
  ring

omit [IsZLattice ℝ Λ] [IsZLattice ℝ Λ'] in
private lemma nearEnergy_map_le (hs : 0 < s) {K l : ℝ}
    (hK : ∀ r, 0 < r → near s (r / l) ≤ l ^ s * near s r + K * (l ^ 2 - 1) * near s (r / 2))
    (hl : 0 < l) (A : Euc d ≃ₗ[ℝ] Euc d) (hA : ∀ x, A x ∈ Λ' ↔ x ∈ Λ)
    (hAl : ∀ x, ‖x‖ / l ≤ ‖A x‖) {n : ℕ} {ω : Fin n → Euc d}
    (hω : ∀ i j, i ≠ j → ω i - ω j ∉ Λ) :
    nearEnergy Λ' s (fun j ↦ A (ω j)) ≤ l ^ s * nearEnergy Λ s ω +
      K * (l ^ 2 - 1) * ∑ k, ∑ j with j ≠ k, ∑' v : Λ, near s (‖ω k - ω j + v‖ / 2) := by
  simp only [nearEnergy, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
  have hx : ω k - ω j ∉ Λ := hω k j (Finset.mem_filter.1 hj).2.symm
  set x := ω k - ω j
  rw [← tsum_mul_left, ← tsum_mul_left, ← ((summable_near Λ s x).mul_left _).tsum_add
    ((summable_near_half Λ s x).mul_left _), ← (mapEquiv A hA).tsum_eq]
  refine Summable.tsum_le_tsum (fun v ↦ ?_) ((mapEquiv A hA).summable_iff.2 (summable_near Λ' s _))
    (((summable_near Λ s x).mul_left _).add ((summable_near_half Λ s x).mul_left _))
  have hr : 0 < ‖x + v‖ := (norm_nonneg _).lt_of_ne' (norm_add_coe_ne_zero hx v)
  change near s ‖A (ω k) - A (ω j) + A (v : Euc d)‖ ≤ _
  rw [← map_sub, ← map_add]
  exact (near_anti hs (div_pos hr hl) (hAl _)).trans (hK _ hr)

private lemma farEnergy_map_le (hs : 0 < s) (A : Euc d ≃ₗ[ℝ] Euc d)
    (hA : ∀ x, A x ∈ Λ' ↔ x ∈ Λ) (hA1 : ∀ x, ‖A x‖ ≤ ‖x‖) {n : ℕ} (ω : Fin n → Euc d) :
    farEnergy Λ' s (fun j ↦ A (ω j)) ≤
      ZLattice.covolume Λ / ZLattice.covolume Λ' * farEnergy Λ s ω := by
  obtain ⟨e, he⟩ := exists_dualEquiv A hA
  have hV := ZLattice.covolume_pos Λ
  have hV' := ZLattice.covolume_pos Λ'
  rw [farEnergy, farEnergy, ← mul_assoc, div_mul_eq_mul_div, mul_inv_cancel₀ hV.ne', one_div]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← e.tsum_eq]
  refine Summable.tsum_le_tsum (fun w ↦ ?_) (summable_structureFactor_mul_far Λ' hs _)
    (e.summable_iff.2 (summable_structureFactor_mul_far Λ hs ω))
  have h1 : structureFactor (fun j ↦ A (ω j)) (w : Euc d) = structureFactor ω (e w) := by
    simp only [structureFactor, he, LinearMap.adjoint_inner_right, map_sub,
      LinearEquiv.coe_toLinearMap]
  have h2 : ‖((e w : dualLattice Λ) : Euc d)‖ ≤ ‖(w : Euc d)‖ := by
    have h3 : ‖((e w : dualLattice Λ) : Euc d)‖ ^ 2 ≤
        ‖((e w : dualLattice Λ) : Euc d)‖ * ‖(w : Euc d)‖ := by
      rw [← real_inner_self_eq_norm_sq]
      nth_rw 2 [he]
      rw [LinearMap.adjoint_inner_right]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hA1 _) (norm_nonneg _))
    have h4 : 0 < ‖((e w : dualLattice Λ) : Euc d)‖ :=
      (norm_nonneg _).lt_of_ne' (norm_coe_ne_zero (e w))
    rw [sq] at h3
    exact le_of_mul_le_mul_left h3 h4
  rw [h1]
  exact mul_le_mul_of_nonneg_left
    (far_anti hs ((norm_nonneg _).lt_of_ne' (norm_coe_ne_zero (e w))) h2)
    (structureFactor_nonneg _ _)

/-- **Stability of the energy.** Let `A` be a linear map from `Λ` onto `Λ'` that shortens the
lengths, by a factor `1/λ` at most, `1 ≤ λ ≤ √2`. Then the energy of the image of a configuration is
bounded by that of the configuration, with the factor `μ` near `1` and an error of the size
`λ² - 1`, for which the lattice `Λh = Λ / 2` is used. -/
theorem exists_energy_map_le (hs : 0 < s) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (d : ℕ) (Λ Λ' Λh : Submodule ℤ (Euc d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
      [DiscreteTopology Λ'] [IsZLattice ℝ Λ'] [DiscreteTopology Λh] [IsZLattice ℝ Λh]
      (A : Euc d ≃ₗ[ℝ] Euc d) (l μ : ℝ), 1 ≤ l → l ^ 2 ≤ 2 → l ^ s ≤ μ →
      ZLattice.covolume Λ / ZLattice.covolume Λ' ≤ μ → (∀ x, A x ∈ Λ' ↔ x ∈ Λ) →
      (∀ x, (1 / 2 : ℝ) • x ∈ Λh ↔ x ∈ Λ) → (∀ x, ‖A x‖ ≤ ‖x‖) → (∀ x, ‖x‖ / l ≤ ‖A x‖) →
      ∀ (n : ℕ) (ω : Fin n → Euc d), (∀ i j, i ≠ j → ω i - ω j ∉ Λ) →
        energy Λ' s (fun j ↦ A (ω j)) + n * farMean Λ' s ≤
          μ * (energy Λ s ω + n * farMean Λ s) + K * (l ^ 2 - 1) *
            (energy Λh s (fun j ↦ (1 / 2 : ℝ) • ω j) + n * farMean Λh s) := by
  obtain ⟨K, hK0, hK⟩ := exists_near_div_le hs
  refine ⟨K, hK0, fun d Λ Λ' Λh _ _ _ _ _ _ A l μ hl hl2 hμ hμ' hA hh hA1 hAl n ω hω ↦ ?_⟩
  have h1 := nearEnergy_map_le hs (fun r hr ↦ hK r l hr hl hl2) (by linarith) A hA hAl hω
  have h2 := farEnergy_map_le hs A hA hA1 ω
  rw [← nearEnergy_half hh] at h1
  have h3 := mul_le_mul_of_nonneg_right hμ (nearEnergy_nonneg Λ hs ω)
  have h4 := mul_le_mul_of_nonneg_right hμ' (farEnergy_nonneg Λ hs ω)
  have h5 : 0 ≤ K * (l ^ 2 - 1) := mul_nonneg hK0 (by linarith [one_le_pow₀ hl (n := 2)])
  have h6 := mul_nonneg h5 (farEnergy_nonneg Λh hs fun j ↦ (1 / 2 : ℝ) • ω j)
  rw [energy_eq Λ hs, energy_eq Λ' hs, energy_eq Λh hs]
  linear_combination h1 + h2 + h3 + h4 + h6

end Map

end PeriodicRiesz
