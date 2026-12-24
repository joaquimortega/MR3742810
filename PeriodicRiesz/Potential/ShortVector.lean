/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Potential.Basic
import TauCeti.Algebra.Module.ZLattice.Summable

/-!
# Positivity of the Epstein zeta function of a lattice with a short vector

Positivity for lattices with a short vector (Remark 2 of the paper, where a result of Terras is
quoted): if `0 < δ < 1` and `d` is large, then `ζ_Λ(δ d) > 0` for every lattice of covolume `1`
with a vector `v ≠ 0` such that `|v|² ≤ δ d / (2πe)`. The condition printed in Remark 2 is
`|v|² ≤ δ² d / (πe)`, see item 1.15 of `NOTEBOOK.md`.

The proof moves the cut of the integrals in (1) from `1` to `π`: with `s = δ d`,
`Γ(s/2) ζ_Λ(s) ≥ 2 π^{s/2} (∫_1^∞ e^{-π|v|²τ} τ^{s/2-1} dτ - 1/s - 1/(d - s))`
for every `v ∈ Λ \ {0}`.

## Implementation notes

Only a lower bound is needed on `[1, π]`, so the terms `w ≠ 0` of the dual lattice are dropped in
the Poisson formula before integrating: `∑_{v ∈ Λ} e^{-t|v|²} ≥ (π/t)^{d/2}`.
-/

public section

open MeasureTheory Set Filter Module Topology
open scoped Real

namespace PeriodicRiesz

variable {d : ℕ}

/-- The integral `∫_S e^{-r² t} t^{s/2-1} dt`. -/
private noncomputable def gaussMellin (s r : ℝ) (S : Set ℝ) : ℝ :=
  ∫ t in S, Real.exp (-(r ^ 2 * t)) * t ^ (s / 2 - 1)

private lemma gaussMellin_nonneg (s r : ℝ) {S : Set ℝ} (hS : MeasurableSet S) (h : S ⊆ Ioi 0) :
    0 ≤ gaussMellin s r S :=
  setIntegral_nonneg hS fun _ ht ↦
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt (h ht)) _)

private lemma integrableOn_gaussMellin {s r : ℝ} (hs : 0 < s) (hr : r ≠ 0) :
    IntegrableOn (fun t ↦ Real.exp (-(r ^ 2 * t)) * t ^ (s / 2 - 1)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := s / 2 - 1) (p := 1) (b := r ^ 2)
    (by linarith) one_pos (by positivity)
  refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [Real.rpow_one, neg_mul]
  rw [mul_comm]

private lemma nearTerm_eq_gaussMellin (s r : ℝ) :
    nearTerm s r = ((gaussMellin s r (Ioi 1) / Real.Gamma (s / 2) : ℝ) : ℂ) := by
  rw [nearTerm_ofReal, gaussMellin, ← integral_div]
  simp only [mul_div_assoc]

private lemma farTerm_eq_integral_div (d : ℕ) (s r : ℝ) :
    farTerm d s r = (((∫ t in Ioc (0 : ℝ) 1, (π / t) ^ ((d : ℝ) / 2) *
      Real.exp (-(π ^ 2 * r ^ 2 / t)) * t ^ (s / 2 - 1)) / Real.Gamma (s / 2) : ℝ) : ℂ) := by
  rw [farTerm_ofReal, ← integral_div]
  simp only [mul_div_assoc]

variable (Λ : Submodule ℤ (Euc d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

omit [IsZLattice ℝ Λ] in
private lemma summable_gaussian {t : ℝ} (ht : 0 < t) :
    Summable fun v : Λ ↦ Real.exp (-(‖(v : Euc d)‖ ^ 2 * t)) := by
  refine (ZLattice.summable_exp_neg_mul_norm_add_sq Λ ht (0 : Euc d)).congr fun v ↦ ?_
  rw [zero_add, neg_mul, mul_comm]

/-- By the Poisson formula, `∑_{v ∈ Λ} e^{-t|v|²} ≥ (π/t)^{d/2}` if `|Λ| = 1`. -/
private lemma rpow_le_tsum_gaussian (hΛ : ZLattice.covolume Λ = 1) {t : ℝ} (ht : 0 < t) :
    (π / t) ^ ((d : ℝ) / 2) ≤ ∑' v : Λ, Real.exp (-(‖(v : Euc d)‖ ^ 2 * t)) := by
  set g : dualLattice Λ → ℝ := fun w ↦
    (π / t) ^ ((d : ℝ) / 2) * Real.exp (-(π ^ 2 * ‖(w : Euc d)‖ ^ 2 / t)) with hg
  have hgsum : Summable g := by
    refine ((ZLattice.summable_exp_neg_mul_norm_add_sq (dualLattice Λ)
      (c := π ^ 2 / t) (by positivity) (0 : Euc d)).mul_left ((π / t) ^ ((d : ℝ) / 2))).congr
      fun w ↦ ?_
    simp only [hg, zero_add]
    ring_nf
  have key := tsum_exp_neg_mul_norm_add_sq Λ ht 0
  simp only [zero_add, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    hΛ, Complex.ofReal_one, inv_one, one_mul] at key
  rw [← Complex.ofReal_tsum, ← Complex.ofReal_tsum, Complex.ofReal_inj] at key
  rw [key]
  refine le_trans (le_of_eq ?_) (hgsum.le_tsum 0 fun w _ ↦ by positivity)
  simp [hg]

omit [IsZLattice ℝ Λ] in
private lemma summable_gaussMellin {s : ℝ} (hs : 0 < s) {S : Set ℝ} (hS : MeasurableSet S)
    (h : S ⊆ Ioi 1) : Summable fun w : {w : Λ // w ≠ 0} ↦ gaussMellin s ‖(w.val : Euc d)‖ S := by
  have h1 : Summable fun w : {w : Λ // w ≠ 0} ↦ gaussMellin s ‖(w.val : Euc d)‖ (Ioi 1) :=
    summable_integral_exp_neg_sq_mul_rpow_Ioi (summable_exp_neg_norm_sq_half_ne_zero Λ) _
  refine h1.of_nonneg_of_le
    (fun w ↦ gaussMellin_nonneg _ _ hS (h.trans (Ioi_subset_Ioi zero_le_one))) fun w ↦ ?_
  refine setIntegral_mono_set
    ((integrableOn_gaussMellin hs (norm_coe_ne_zero w)).mono_set (Ioi_subset_Ioi zero_le_one))
    ?_ (.of_forall h)
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t (ht : 1 < t) ↦ ?_)
  exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith) _)

/-- The Gaussian sum over `Λ \ {0}` times `t^{s/2-1}` is integrable on `(1, π]`. -/
private lemma integrableOn_tsum_gaussian_mul_rpow {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t ↦ ∑' w : {w : Λ // w ≠ 0},
      Real.exp (-(‖(w.val : Euc d)‖ ^ 2 * t)) * t ^ (s / 2 - 1)) (Ioc 1 π) := by
  set F : {w : Λ // w ≠ 0} → ℝ → ℝ := fun w t ↦
    Real.exp (-(‖(w.val : Euc d)‖ ^ 2 * t)) * t ^ (s / 2 - 1)
  have hsub1 : Ioc (1 : ℝ) π ⊆ Ioi 0 := fun t ht ↦ lt_trans one_pos ht.1
  have hFint (w : {w : Λ // w ≠ 0}) : Integrable (F w) (volume.restrict (Ioc 1 π)) :=
    (integrableOn_gaussMellin hs (norm_coe_ne_zero w)).mono_set hsub1
  have hFnorm : Summable fun w ↦ ∫ t in Ioc 1 π, ‖F w t‖ := by
    refine (summable_gaussMellin Λ hs measurableSet_Ioc Ioc_subset_Ioi_self).congr
      fun w ↦ setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    exact (Real.norm_of_nonneg
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hsub1 ht).le _))).symm
  have hmeas : AEStronglyMeasurable (fun t ↦ ∑' w, F w t) (volume.restrict (Ioc 1 π)) := by
    refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset {w : Λ // w ≠ 0}))
      (f := fun A t ↦ ∑ w ∈ A, F w t)
      (fun A ↦ (integrable_finsetSum A fun w _ ↦ hFint w).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht ↦ ?_)
    exact (((summable_gaussian Λ (hsub1 ht)).subtype fun w : Λ ↦ w ≠ 0).mul_right
      (t ^ (s / 2 - 1))).hasSum
  refine ⟨hmeas, ?_⟩
  have hFn (w : {w : Λ // w ≠ 0}) : ∫⁻ t in Ioc 1 π, ‖F w t‖ₑ =
      ENNReal.ofReal (∫ t in Ioc 1 π, ‖F w t‖) :=
    (ofReal_integral_norm_eq_lintegral_eNorm (hFint w)).symm
  refine lt_of_le_of_lt (lintegral_mono fun t ↦ eNorm_tsum_le_tsum_eNorm) ?_
  rw [lintegral_tsum fun w ↦ (hFint w).aestronglyMeasurable.eNorm, tsum_congr hFn,
    ← ENNReal.ofReal_tsum_of_nonneg (fun w ↦ integral_nonneg fun t ↦ norm_nonneg _) hFnorm]
  exact ENNReal.ofReal_lt_top

/-- The pointwise lower bound on `(1, π]` that the Poisson formula gives. -/
private lemma sub_rpow_le_tsum_gaussian_mul_rpow (hΛ : ZLattice.covolume Λ = 1) (s : ℝ) {t : ℝ}
    (ht : 0 < t) :
    π ^ ((d : ℝ) / 2) * t ^ ((s - d) / 2 - 1) - t ^ (s / 2 - 1) ≤
      ∑' w : {w : Λ // w ≠ 0}, Real.exp (-(‖(w.val : Euc d)‖ ^ 2 * t)) * t ^ (s / 2 - 1) := by
  have hpow : π ^ ((d : ℝ) / 2) * t ^ ((s - d) / 2 - 1) =
      (π / t) ^ ((d : ℝ) / 2) * t ^ (s / 2 - 1) := by
    rw [Real.div_rpow Real.pi_pos.le ht.le, div_mul_eq_mul_div, mul_div_assoc,
      ← Real.rpow_sub ht]
    congr 2
    ring
  have hP := rpow_le_tsum_gaussian Λ hΛ ht
  rw [tsum_eq_apply_add_tsum_ne (summable_gaussian Λ ht) 0] at hP
  simp only [ZeroMemClass.coe_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_mul, neg_zero, Real.exp_zero] at hP
  rw [tsum_mul_right, hpow, ← sub_one_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ht.le _)

private lemma integral_sub_rpow_Ioc_pi (d : ℕ) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∫ t in Ioc (1 : ℝ) π, (π ^ ((d : ℝ) / 2) * t ^ ((s - d) / 2 - 1) - t ^ (s / 2 - 1)) =
      2 / (d - s) * (π ^ ((d : ℝ) / 2) - π ^ (s / 2)) - 2 / s * (π ^ (s / 2) - 1) := by
  have hπ1 : 1 ≤ π := by linarith [Real.two_le_pi]
  have hds : (d : ℝ) - s ≠ 0 := by linarith
  have h0 : (0 : ℝ) ∉ uIcc 1 π := by
    rw [uIcc_of_le hπ1]
    exact fun h ↦ absurd h.1 (by norm_num)
  have hne1 : (s - d) / 2 - 1 ≠ -1 := fun h ↦ hds (by linarith)
  have hne2 : s / 2 - 1 ≠ -1 := fun h ↦ hs.ne' (by linarith)
  rw [← intervalIntegral.integral_of_le hπ1, intervalIntegral.integral_sub
      ((intervalIntegral.intervalIntegrable_rpow (.inr h0)).const_mul _)
      (intervalIntegral.intervalIntegrable_rpow (.inr h0)),
    intervalIntegral.integral_const_mul, integral_rpow (.inr ⟨hne1, h0⟩),
    integral_rpow (.inr ⟨hne2, h0⟩)]
  have hPQ : π ^ ((d : ℝ) / 2) * π ^ ((s - d) / 2) = π ^ (s / 2) := by
    rw [← Real.rpow_add Real.pi_pos]
    congr 1
    ring
  have hsd' : s - d ≠ 0 := fun h ↦ hds (by linarith)
  simp only [sub_add_cancel, Real.one_rpow]
  rw [← hPQ]
  field_simp
  ring

/-- The terms of `(1, π]`. -/
private lemma le_tsum_gaussMellin_Ioc_pi (hΛ : ZLattice.covolume Λ = 1) {s : ℝ} (hs : 0 < s)
    (hsd : s < d) :
    2 / (d - s) * (π ^ ((d : ℝ) / 2) - π ^ (s / 2)) - 2 / s * (π ^ (s / 2) - 1) ≤
      ∑' w : {w : Λ // w ≠ 0}, gaussMellin s ‖(w.val : Euc d)‖ (Ioc 1 π) := by
  have hπ1 : 1 ≤ π := by linarith [Real.two_le_pi]
  have hsub1 : Ioc (1 : ℝ) π ⊆ Ioi 0 := fun t ht ↦ lt_trans one_pos ht.1
  have h0 : (0 : ℝ) ∉ uIcc 1 π := by
    rw [uIcc_of_le hπ1]
    exact fun h ↦ absurd h.1 (by norm_num)
  have hswap : ∑' w : {w : Λ // w ≠ 0}, gaussMellin s ‖(w.val : Euc d)‖ (Ioc 1 π) =
      ∫ t in Ioc 1 π, ∑' w : {w : Λ // w ≠ 0},
        Real.exp (-(‖(w.val : Euc d)‖ ^ 2 * t)) * t ^ (s / 2 - 1) := by
    refine integral_tsum_of_summable_integral_norm
      (fun w ↦ (integrableOn_gaussMellin hs (norm_coe_ne_zero w)).mono_set hsub1) ?_
    refine (summable_gaussMellin Λ hs measurableSet_Ioc Ioc_subset_Ioi_self).congr
      fun w ↦ setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    exact (Real.norm_of_nonneg
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hsub1 ht).le _))).symm
  rw [hswap, ← integral_sub_rpow_Ioc_pi d hs hsd]
  refine setIntegral_mono_on ?_ (integrableOn_tsum_gaussian_mul_rpow Λ hs) measurableSet_Ioc
    fun t ht ↦ sub_rpow_le_tsum_gaussian_mul_rpow Λ hΛ s (hsub1 ht)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hπ1).mp
    (((intervalIntegral.intervalIntegrable_rpow (.inr h0)).const_mul _).sub
      (intervalIntegral.intervalIntegrable_rpow (.inr h0)))

/-- The substitution `t = π τ`. -/
private lemma gaussMellin_Ioi_pi (s r : ℝ) :
    gaussMellin s r (Ioi π) =
      π ^ (s / 2) * ∫ τ in Ioi (1 : ℝ), Real.exp (-(π * r ^ 2 * τ)) * τ ^ (s / 2 - 1) := by
  set I : ℝ := ∫ τ in Ioi (1 : ℝ), Real.exp (-(π * r ^ 2 * τ)) * τ ^ (s / 2 - 1) with hIdef
  have h := integral_comp_mul_left_Ioi
    (fun t ↦ Real.exp (-(r ^ 2 * t)) * t ^ (s / 2 - 1)) 1 Real.pi_pos
  have h' : ∫ x in Ioi (1 : ℝ), Real.exp (-(r ^ 2 * (π * x))) * (π * x) ^ (s / 2 - 1) =
      π ^ (s / 2 - 1) * I := by
    rw [hIdef, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 1 < x) ↦ ?_
    rw [Real.mul_rpow Real.pi_pos.le (by linarith),
      show r ^ 2 * (π * x) = π * r ^ 2 * x by ring]
    ring
  rw [h', mul_one, smul_eq_mul, Real.rpow_sub_one Real.pi_ne_zero] at h
  rw [gaussMellin, ← mul_inv_cancel_left₀ Real.pi_ne_zero (∫ t in Ioi π, _), ← h]
  field_simp

omit [IsZLattice ℝ Λ] in
/-- The terms of `(π, ∞)`: it is enough to keep those of `v` and `-v`. -/
private lemma two_mul_le_tsum_gaussMellin_Ioi_pi {s : ℝ} (hs : 0 < s) {v : Euc d} (hv : v ∈ Λ)
    (hv0 : v ≠ 0) :
    2 * (π ^ (s / 2) * ∫ τ in Ioi (1 : ℝ),
        Real.exp (-(π * ‖v‖ ^ 2 * τ)) * τ ^ (s / 2 - 1)) ≤
      ∑' w : {w : Λ // w ≠ 0}, gaussMellin s ‖(w.val : Euc d)‖ (Ioi π) := by
  have hπ1 : 1 ≤ π := by linarith [Real.two_le_pi]
  set a : {w : Λ // w ≠ 0} := ⟨⟨v, hv⟩, by simpa [Subtype.ext_iff] using hv0⟩ with ha
  set b : {w : Λ // w ≠ 0} := ⟨-a.val, neg_ne_zero.mpr a.property⟩ with hb
  have hab : a ≠ b := by
    intro h
    have h1 : v = -v := congrArg (fun w : {w : Λ // w ≠ 0} ↦ (w.val : Euc d)) h
    have h2 : (2 : ℝ) • v = 0 := by rw [two_smul]; nth_rw 2 [h1]; exact add_neg_cancel v
    exact hv0 ((smul_eq_zero.mp h2).resolve_left two_ne_zero)
  have h := (summable_gaussMellin Λ hs measurableSet_Ioi (Ioi_subset_Ioi hπ1)).sum_le_tsum {a, b}
    fun w _ ↦ gaussMellin_nonneg _ _ measurableSet_Ioi (Ioi_subset_Ioi Real.pi_pos.le)
  rw [Finset.sum_pair hab] at h
  have hna : ‖(a.val : Euc d)‖ = ‖v‖ := rfl
  have hnb : ‖(b.val : Euc d)‖ = ‖v‖ := by simp [hb, ha]
  rw [hna, hnb, gaussMellin_Ioi_pi] at h
  linarith

omit [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
/-- `ζ_Λ(s)` for real `s > 0` and `|Λ| = 1`, written with real integrals. -/
private lemma epsteinZeta_eq_gaussMellin (hΛ : ZLattice.covolume Λ = 1) {s : ℝ} (hs : 0 < s) :
    epsteinZeta Λ (s : ℂ) =
      (((∑' w : {w : Λ // w ≠ 0}, gaussMellin s ‖(w.val : Euc d)‖ (Ioi 1)) /
          Real.Gamma (s / 2) +
        (∑' w : {w : dualLattice Λ // w ≠ 0}, ∫ t in Ioc (0 : ℝ) 1,
          (π / t) ^ ((d : ℝ) / 2) * Real.exp (-(π ^ 2 * ‖(w.val : Euc d)‖ ^ 2 / t)) *
            t ^ (s / 2 - 1)) / Real.Gamma (s / 2) -
        (s / 2 * Real.Gamma (s / 2))⁻¹ -
        2 * π ^ ((d : ℝ) / 2) / (Real.Gamma (s / 2) * (d - s)) : ℝ) : ℂ) := by
  have h1 : Complex.Gamma ((s : ℂ) / 2 + 1) = ((s / 2 * Real.Gamma (s / 2) : ℝ) : ℂ) := by
    rw [← Real.Gamma_add_one (by positivity), ← Complex.Gamma_ofReal]
    push_cast
    rfl
  have h2 : Complex.Gamma ((s : ℂ) / 2) = (Real.Gamma (s / 2) : ℂ) := by
    rw [← Complex.Gamma_ofReal]
    push_cast
    rfl
  have h3 : (π : ℂ) ^ ((d : ℂ) / 2) = ((π ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow Real.pi_pos.le]
    push_cast
    rfl
  rw [epsteinZeta, h1, h2, h3, hΛ]
  simp only [nearTerm_eq_gaussMellin, farTerm_eq_integral_div, ← Complex.ofReal_tsum,
    tsum_div_const]
  push_cast
  ring

/-- The lower bound `Γ(s/2) ζ_Λ(s) ≥ 2 π^{s/2} (∫_1^∞ e^{-π|v|²τ} τ^{s/2-1} dτ - 1/s - 1/(d-s))`
gives the positivity of `ζ_Λ(s)`. -/
private lemma re_epsteinZeta_pos (hΛ : ZLattice.covolume Λ = 1) {s : ℝ} (hs : 0 < s)
    (hsd : s < d) {v : Euc d} (hv : v ∈ Λ) (hv0 : v ≠ 0)
    (hI : 1 / s + 1 / (d - s) < ∫ τ in Ioi (1 : ℝ),
      Real.exp (-(π * ‖v‖ ^ 2 * τ)) * τ ^ (s / 2 - 1)) :
    0 < (epsteinZeta Λ (s : ℂ)).re := by
  have hG : 0 < Real.Gamma (s / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hπ1 : 1 ≤ π := by linarith [Real.two_le_pi]
  have hsplit (w : {w : Λ // w ≠ 0}) : gaussMellin s ‖(w.val : Euc d)‖ (Ioi 1) =
      gaussMellin s ‖(w.val : Euc d)‖ (Ioc 1 π) + gaussMellin s ‖(w.val : Euc d)‖ (Ioi π) := by
    have hi := integrableOn_gaussMellin hs (norm_coe_ne_zero w)
    rw [gaussMellin, gaussMellin, gaussMellin, ← Ioc_union_Ioi_eq_Ioi hπ1,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hi.mono_set fun t ht ↦ lt_trans one_pos ht.1)
        (hi.mono_set (Ioi_subset_Ioi Real.pi_pos.le))]
  set P : ℝ := π ^ ((d : ℝ) / 2) with hP
  set Q : ℝ := π ^ (s / 2)
  have : 0 < Q := by positivity
  set I : ℝ := ∫ τ in Ioi (1 : ℝ), Real.exp (-(π * ‖v‖ ^ 2 * τ)) * τ ^ (s / 2 - 1)
  set N₀ : ℝ := ∑' w : {w : Λ // w ≠ 0}, gaussMellin s ‖(w.val : Euc d)‖ (Ioi 1) with hN₀
  have hN : 2 / (d - s) * (P - Q) - 2 / s * (Q - 1) + 2 * (Q * I) ≤ N₀ := by
    rw [hN₀, tsum_congr hsplit,
      (summable_gaussMellin Λ hs measurableSet_Ioc Ioc_subset_Ioi_self).tsum_add
        (summable_gaussMellin Λ hs measurableSet_Ioi (Ioi_subset_Ioi hπ1))]
    exact add_le_add (le_tsum_gaussMellin_Ioc_pi Λ hΛ hs hsd)
      (two_mul_le_tsum_gaussMellin_Ioi_pi Λ hs hv hv0)
  set N₁ : ℝ := ∑' w : {w : dualLattice Λ // w ≠ 0}, ∫ t in Ioc (0 : ℝ) 1,
    (π / t) ^ ((d : ℝ) / 2) * Real.exp (-(π ^ 2 * ‖(w.val : Euc d)‖ ^ 2 / t)) *
      t ^ (s / 2 - 1) with hN₁
  have hN₁0 : 0 ≤ N₁ := tsum_nonneg fun w ↦ setIntegral_nonneg measurableSet_Ioc fun t ht ↦ by
    have := ht.1
    positivity
  rw [epsteinZeta_eq_gaussMellin Λ hΛ hs, Complex.ofReal_re, ← hN₀, ← hN₁, ← hP]
  have hmain : 0 < N₀ + N₁ - 2 / s - 2 * P / (d - s) := by
    have h1 : 0 < 2 * Q * (I - (1 / s + 1 / (d - s))) := mul_pos (by positivity) (by linarith)
    have h2 : 2 * Q * (I - (1 / s + 1 / (d - s))) =
        2 / (d - s) * (P - Q) - 2 / s * (Q - 1) + 2 * (Q * I) - 2 / s - 2 * P / (d - s) := by
      ring
    linarith
  have heq : N₀ / Real.Gamma (s / 2) + N₁ / Real.Gamma (s / 2) -
      (s / 2 * Real.Gamma (s / 2))⁻¹ - 2 * P / (Real.Gamma (s / 2) * (d - s)) =
      (N₀ + N₁ - 2 / s - 2 * P / (d - s)) / Real.Gamma (s / 2) := by
    field_simp
  rw [heq]
  exact div_pos hmain hG

/-- `∫_1^∞ e^{-π r² τ} τ^{s/2-1} dτ ≥ e^{-1/4} / (2 √s)` if `π r² ≤ s/(2e)` and `s ≥ 1`. -/
private lemma le_integral_of_short {s r : ℝ} (hs : 1 ≤ s) (hr : r ≠ 0)
    (h : π * r ^ 2 ≤ s / (2 * Real.exp 1)) :
    Real.exp (-(1 / 4)) / (2 * √s) ≤
      ∫ τ in Ioi (1 : ℝ), Real.exp (-(π * r ^ 2 * τ)) * τ ^ (s / 2 - 1) := by
  have hs0 : 0 < s := by linarith
  set e := Real.exp 1 with he
  have he1 : 1 < e := Real.one_lt_exp_iff.mpr one_pos
  have he0 : 0 < e := by positivity
  set a := (√s)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hs)
  have ha2 : a ^ 2 = s⁻¹ := by rw [ha, inv_pow, Real.sq_sqrt hs0.le]
  have hsub : Ioc e (e * (1 + a)) ⊆ Ioi 1 := fun τ hτ ↦ lt_trans he1 hτ.1
  have hint : IntegrableOn (fun τ ↦ Real.exp (-(π * r ^ 2 * τ)) * τ ^ (s / 2 - 1)) (Ioi 1) := by
    have hr' : √π * r ≠ 0 := mul_ne_zero (by positivity) hr
    have h' := (integrableOn_gaussMellin hs0 hr').mono_set (Ioi_subset_Ioi zero_le_one)
    simpa only [mul_pow, Real.sq_sqrt Real.pi_pos.le] using h'
  have hpt : ∀ τ ∈ Ioc e (e * (1 + a)), Real.exp (-(1 / 4)) / (e * (1 + a)) ≤
      Real.exp (-(π * r ^ 2 * τ)) * τ ^ (s / 2 - 1) := by
    intro τ hτ
    have hτ0 : 0 < τ := lt_trans he0 hτ.1
    set σ := τ / e with hσ
    have hτσ : τ = e * σ := by rw [hσ]; field_simp
    have hσ1 : 1 ≤ σ := (one_le_div he0).mpr hτ.1.le
    have hσ2 : σ ≤ 1 + a := (div_le_iff₀' he0).mpr hτ.2
    have hlog : σ - 1 - (σ - 1) ^ 2 / 2 ≤ Real.log σ := by
      have h1 := Real.le_log_one_add_of_nonneg (x := σ - 1) (by linarith)
      rw [add_sub_cancel] at h1
      refine le_trans ?_ h1
      rw [le_div_iff₀ (by linarith)]
      nlinarith [pow_nonneg (sub_nonneg.mpr hσ1) 3]
    have hsq : (σ - 1) ^ 2 ≤ s⁻¹ := by
      rw [← ha2]
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hexp : Real.exp (-(1 / 4)) * τ⁻¹ ≤
        Real.exp (-(s / (2 * e) * τ)) * τ ^ (s / 2 - 1) := by
      rw [Real.rpow_sub_one hτ0.ne', div_eq_mul_inv (τ ^ (s / 2)), ← mul_assoc,
        Real.rpow_def_of_pos hτ0, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr hτ0.le)
      have hlogτ : Real.log τ = 1 + Real.log σ := by
        rw [hτσ, Real.log_mul he0.ne' (by positivity), he, Real.log_exp]
      have hmul : s / (2 * e) * τ = s / 2 * σ := by
        rw [hτσ]
        field_simp
      have h2 : s * (σ - 1) ^ 2 ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hsq hs0.le
        rwa [mul_inv_cancel₀ hs0.ne'] at this
      have h3 := mul_le_mul_of_nonneg_left hlog (show 0 ≤ s / 2 by positivity)
      rw [hlogτ, hmul]
      linear_combination h3 + (1 / 4 : ℝ) * h2
    calc Real.exp (-(1 / 4)) / (e * (1 + a))
        ≤ Real.exp (-(1 / 4)) * τ⁻¹ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ hτ0 hτ.2) (Real.exp_pos _).le
      _ ≤ Real.exp (-(s / (2 * e) * τ)) * τ ^ (s / 2 - 1) := hexp
      _ ≤ Real.exp (-(π * r ^ 2 * τ)) * τ ^ (s / 2 - 1) := by
          gcongr
  have hlen : e * (1 + a) - e = e * a := by ring
  calc Real.exp (-(1 / 4)) / (2 * √s) = Real.exp (-(1 / 4)) * (a / 2) := by
        rw [ha]
        field_simp
    _ ≤ Real.exp (-(1 / 4)) * (a / (1 + a)) := by
        gcongr
        linarith
    _ = ∫ _ in Ioc e (e * (1 + a)), Real.exp (-(1 / 4)) / (e * (1 + a)) := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le (by nlinarith), hlen, smul_eq_mul]
        field_simp
    _ ≤ ∫ τ in Ioc e (e * (1 + a)), Real.exp (-(π * r ^ 2 * τ)) * τ ^ (s / 2 - 1) :=
        setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne) (hint.mono_set hsub)
          measurableSet_Ioc hpt
    _ ≤ _ := by
        refine setIntegral_mono_set hint ?_ (.of_forall fun _ hτ ↦ hsub hτ)
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun τ (hτ : 1 < τ) ↦ ?_)
        have : 0 < τ := by linarith
        positivity

/-- Positivity for lattices with a short vector: if `0 < δ < 1` and `d` is large, then
`ζ_Λ(δ d) > 0` for every lattice of covolume `1` with `v ∈ Λ \ {0}`, `|v|² ≤ δ d / (2πe)`. -/
theorem eventually_re_epsteinZeta_pos {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ d : ℕ in atTop, ∀ (Λ : Submodule ℤ (Euc d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ],
      ZLattice.covolume Λ = 1 →
      (∃ v ∈ Λ, v ≠ 0 ∧ ‖v‖ ^ 2 ≤ δ * d / (2 * π * Real.exp 1)) →
      0 < (epsteinZeta Λ ((δ * d : ℝ) : ℂ)).re := by
  have hlim : Tendsto (fun d : ℕ ↦ δ * d) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hδ
  have hsqrt := Real.tendsto_sqrt_atTop.comp hlim
  filter_upwards [hlim.eventually_ge_atTop 1,
    hsqrt.eventually_gt_atTop (2 * Real.exp (1 / 4) / (1 - δ)), eventually_gt_atTop 0]
    with d h1 h2 hd Λ _ _ hΛ ⟨v, hv, hv0, hshort⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have : 0 < 1 - δ := by linarith
  set s := δ * d with hs
  have hs0 : 0 < s := by linarith
  have hsd : s < d := by nlinarith
  refine re_epsteinZeta_pos Λ hΛ hs0 hsd hv hv0 (lt_of_lt_of_le ?_
    (le_integral_of_short h1 (norm_ne_zero_iff.mpr hv0) ?_))
  · have hsum : 1 / s + 1 / (d - s) = (1 - δ)⁻¹ / s := by
      have hds : (d : ℝ) - s = d * (1 - δ) := by rw [hs]; ring
      rw [hds, hs]
      field_simp
      ring
    have : 0 < √s := Real.sqrt_pos.mpr hs0
    have : √s * √s = s := Real.mul_self_sqrt hs0.le
    have h3 : 2 * Real.exp (1 / 4) / (1 - δ) < √s := h2
    have h4 : (1 - δ)⁻¹ < Real.exp (-(1 / 4)) * √s / 2 := by
      have h5 := mul_lt_mul_of_pos_left h3 (show 0 < Real.exp (-(1 / 4)) / 2 by positivity)
      have h6 : Real.exp (-(1 / 4)) / 2 * (2 * Real.exp (1 / 4) / (1 - δ)) = (1 - δ)⁻¹ := by
        rw [Real.exp_neg]
        field_simp
      rw [h6] at h5
      linear_combination h5
    have h7 : Real.exp (-(1 / 4)) / (2 * √s) = Real.exp (-(1 / 4)) * √s / 2 / s := by
      rw [eq_div_iff hs0.ne']
      field_simp
      rw [Real.sq_sqrt hs0.le]
    rw [hsum, h7]
    exact div_lt_div_of_pos_right h4 hs0
  · calc π * ‖v‖ ^ 2 ≤ π * (s / (2 * π * Real.exp 1)) :=
          mul_le_mul_of_nonneg_left hshort Real.pi_pos.le
      _ = s / (2 * Real.exp 1) := by field_simp

end PeriodicRiesz
