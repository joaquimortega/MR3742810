/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Energy.Expected
public import PeriodicRiesz.Energy.RiemannSum

/-!
# The expected energy for dilations of a domain

Proposition 2 of the paper.

## Implementation notes

* NOTEBOOK: in the proof of Proposition 2 the paper writes `o(t_N^{1+d/s})` once; it must be
  `o(t_N^{1+s/d})` (as printed it is too weak).
-/

public section

open MeasureTheory Metric Set Filter Module Topology Pointwise Asymptotics
open scoped ENNReal Real

namespace PeriodicRiesz

variable {d : ℕ} (b : Basis (Fin d) ℝ (Euc d)) {s : ℝ}

/-- A fundamental domain of `Λ^*` has measure `1` for `ν`. -/
theorem dualMeasure_fundamentalDomain {b' : Basis (Fin d) ℝ (Euc d)}
    (hb' : latticeOf b' = dualLattice (latticeOf b)) :
    dualMeasure (latticeOf b) (ZSpan.fundamentalDomain b') = 1 := by
  have hcov : ZLattice.covolume (latticeOf b') = (ZLattice.covolume (latticeOf b))⁻¹ := by
    rw [← covolume_dualLattice]
    simp only [hb']
  have hfin : volume (ZSpan.fundamentalDomain b') ≠ ∞ :=
    (ZSpan.fundamentalDomain_isBounded b').measure_lt_top.ne
  have hvol : volume (ZSpan.fundamentalDomain b') =
      ENNReal.ofReal (ZLattice.covolume (latticeOf b))⁻¹ := by
    rw [← hcov, ZLattice.covolume_eq_measure_fundamentalDomain (latticeOf b') volume
      (ZSpan.isAddFundamentalDomain b' volume), ofReal_measureReal hfin]
  have h0 : 0 < ZLattice.covolume (latticeOf b) := ZLattice.covolume_pos _ volume
  rw [dualMeasure, smul_apply, smul_eq_mul, hvol, ← ENNReal.ofReal_mul h0.le,
    mul_inv_cancel₀ h0.ne', ENNReal.ofReal_one]

/-- The sets of frequencies of Definition 2 exist: `Λ^* ∩ N^{1/d} D` is finite for a bounded `D`. -/
theorem exists_frequencies {D : Set (Euc d)} (hD : Bornology.IsBounded D) :
    ∃ κ : ℕ → Finset (Euc d), ∀ N w,
      w ∈ κ N ↔ w ∈ dualLattice (latticeOf b) ∧ w ∈ (N : ℝ) ^ (1 / (d : ℝ)) • D := by
  have h := fun N : ℕ ↦
    finite_inter_smul (dualLattice (latticeOf b)) hD ((N : ℝ) ^ (1 / (d : ℝ)))
  refine ⟨fun N ↦ (h N).toFinset, fun N w ↦ ?_⟩
  simp only [Finite.mem_toFinset, mem_inter_iff, SetLike.mem_coe]

variable {D : Set (Euc d)} {κ : ℕ → Finset (Euc d)}

/-- The number `t_N` of points satisfies `t_N / N → 1`. -/
theorem tendsto_card_frequencies (hd : 0 < d) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hf : volume (frontier D) = 0) (hv : ZLattice.covolume (latticeOf b) * volume.real D = 1)
    (hκ : ∀ N w, w ∈ κ N ↔
      w ∈ dualLattice (latticeOf b) ∧ w ∈ (N : ℝ) ^ (1 / (d : ℝ)) • D) :
    Tendsto (fun N ↦ ((κ N).card : ℝ) / N) atTop (𝓝 1) := by
  have h := tendsto_card_div (dualLattice (latticeOf b)) hd hDb hD.measurableSet hf hκ
  rwa [covolume_dualLattice, div_inv_eq_mul, mul_comm, hv] at h

/-- **Proposition 2.** Let `D` be open and bounded, with a boundary of measure zero and
`|Λ| |D| = 1`, and let `t_N` be the number of points of `Λ^* ∩ N^{1/d} D`. Then
`𝔼 E_{s,Λ} = 2π^{d/2} |Λ|⁻¹ / (Γ(s/2) (d - s)) t_N²
  - π^{s-d/2} Γ((d-s)/2) / (Γ(s/2) |Λ|) I_ν^D(d - s) t_N^{1+s/d} + o(t_N^{1+s/d})`. -/
theorem proposition2 (hs : 0 < s) (hsd : s < d) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hf : volume (frontier D) = 0) (hv : ZLattice.covolume (latticeOf b) * volume.real D = 1)
    (hκ : ∀ N w, w ∈ κ N ↔
      w ∈ dualLattice (latticeOf b) ∧ w ∈ (N : ℝ) ^ (1 / (d : ℝ)) • D) :
    (fun N ↦ ∫ ω, energy (latticeOf b) s ω
          ∂dppMeasure (torusMeasure b) (latticeKernel (κ N)) (κ N).card -
        (2 * π ^ ((d : ℝ) / 2) * (ZLattice.covolume (latticeOf b))⁻¹ /
            (Real.Gamma (s / 2) * (d - s)) * ((κ N).card : ℝ) ^ 2 -
          π ^ (s - (d : ℝ) / 2) * Real.Gamma ((d - s) / 2) /
              (Real.Gamma (s / 2) * ZLattice.covolume (latticeOf b)) *
            contEnergy (dualMeasure (latticeOf b)) D (d - s) *
              ((κ N).card : ℝ) ^ (1 + s / d))) =o[atTop]
      fun N ↦ ((κ N).card : ℝ) ^ (1 + s / d) := by
  have hdr : (0 : ℝ) < d := hs.trans hsd
  have hd : 0 < d := by exact_mod_cast hdr
  have hcov : 0 < ZLattice.covolume (latticeOf b) := ZLattice.covolume_pos _ volume
  set V := ZLattice.covolume (latticeOf b) with hV
  set c₁ := 2 * π ^ ((d : ℝ) / 2) * V⁻¹ / (Real.Gamma (s / 2) * (d - s)) with hc₁
  set c₂ := π ^ (s - (d : ℝ) / 2) * Real.Gamma ((d - s) / 2) / (Real.Gamma (s / 2) * V) with hc₂
  set I := contEnergy (dualMeasure (latticeOf b)) D (d - s) with hI
  set S : ℕ → ℝ := fun N ↦ ((N : ℝ) ^ 2)⁻¹ * ∑ w ∈ κ N, ∑ w' ∈ κ N with w' ≠ w,
    ‖(N : ℝ) ^ (-(1 / (d : ℝ))) • (w - w')‖ ^ (-((d : ℝ) - s)) with hS
  have hSlim : Tendsto S atTop (𝓝 I) := by
    have h := tendsto_sum_sum_norm_rpow (dualLattice (latticeOf b)) hDb hD.measurableSet hf hκ
      (t := d - s) (by linarith) (by linarith)
    have e : I = (ZLattice.covolume (dualLattice (latticeOf b)) ^ 2)⁻¹ *
        ∫ x in D, ∫ y in D, ‖x - y‖ ^ (-((d : ℝ) - s)) := by
      rw [covolume_dualLattice, inv_pow, inv_inv, hI, contEnergy, dualMeasure, ← hV]
      simp only [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hcov.le,
        smul_eq_mul, integral_const_mul]
      ring
    rwa [e]
  have hr := tendsto_card_frequencies b hd hD hDb hf hv hκ
  have htop : Tendsto (fun N ↦ ((κ N).card : ℝ)) atTop atTop := by
    refine (hr.pos_mul_atTop one_pos tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact div_mul_cancel₀ _ (by exact_mod_cast hN.ne')
  have hne : ∀ᶠ N in atTop, 0 < ((κ N).card : ℝ) := htop.eventually_gt_atTop 0
  refine (isLittleO_iff_tendsto' ?_).2 ?_
  · filter_upwards [hne] with N hN h0
    exact absurd h0 (Real.rpow_pos_of_pos hN _).ne'
  have hlim : Tendsto (fun N : ℕ ↦ -c₁ * ((κ N).card : ℝ) ^ (-(s / d)) +
      c₂ * (I - (((κ N).card : ℝ) / N)⁻¹ ^ (1 + s / d) * S N)) atTop (𝓝 0) := by
    have h1 := ((tendsto_rpow_neg_atTop (div_pos hs hdr)).comp htop).const_mul (-c₁)
    have h2 := ((hr.inv₀ one_ne_zero).rpow_const (p := 1 + s / d)
      (Or.inl (inv_ne_zero one_ne_zero))).mul hSlim
    have h3 := h1.add ((h2.const_sub I).const_mul c₂)
    simpa only [Function.comp_def, mul_zero, inv_one, Real.one_rpow, one_mul, sub_self,
      add_zero] using h3
  refine hlim.congr' ?_
  filter_upwards [hne, eventually_gt_atTop 0] with N ht hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hsub : (κ N : Set (Euc d)) ⊆ dualLattice (latticeOf b) := fun w hw ↦
    ((hκ N w).1 hw).1
  -- the sum of Theorem 1 in terms of `S N`
  have hsum : ∑ w ∈ κ N, ∑ w' ∈ κ N with w' ≠ w, 1 / ‖w - w'‖ ^ ((d : ℝ) - s) =
      (N : ℝ) ^ (1 + s / d) * S N := by
    have hterm : ∀ w w' : Euc d, ‖(N : ℝ) ^ (-(1 / (d : ℝ))) • (w - w')‖ ^ (-((d : ℝ) - s)) =
        (N : ℝ) ^ (1 - s / d) * (1 / ‖w - w'‖ ^ ((d : ℝ) - s)) := by
      intro w w'
      have e : -(1 / (d : ℝ)) * -((d : ℝ) - s) = 1 - s / d := by
        field_simp
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hNr.le _),
        Real.mul_rpow (Real.rpow_nonneg hNr.le _) (norm_nonneg _), ← Real.rpow_mul hNr.le,
        e, Real.rpow_neg (norm_nonneg _), one_div]
    have h2 : (N : ℝ) ^ (1 + s / d) * ((N : ℝ) ^ 2)⁻¹ * (N : ℝ) ^ (1 - s / d) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hNr.le, ← Real.rpow_add hNr,
        ← Real.rpow_add hNr]
      convert Real.rpow_zero (N : ℝ) using 2
      push_cast
      ring
    simp only [hS, hterm, ← Finset.mul_sum]
    linear_combination (-(∑ w ∈ κ N, ∑ w' ∈ κ N with w' ≠ w,
      1 / ‖w - w'‖ ^ ((d : ℝ) - s))) * h2
  rw [theorem1 b hs hsd hsub, hsum, ← hV, ← hc₂]
  have hc : 2 * π ^ ((d : ℝ) / 2) / (Real.Gamma (s / 2) * (d - s) * V) = c₁ := by
    rw [hc₁]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hc]
  have hpow : ((κ N).card : ℝ) ^ (1 + s / d) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  have e1 : ((κ N).card : ℝ) ^ (-(s / d)) =
      (κ N).card / ((κ N).card : ℝ) ^ (1 + s / d) := by
    rw [eq_div_iff hpow, ← Real.rpow_add ht]
    convert Real.rpow_one ((κ N).card : ℝ) using 2
    ring
  have e2 : (((κ N).card : ℝ) / N)⁻¹ ^ (1 + s / d) =
      (N : ℝ) ^ (1 + s / d) / ((κ N).card : ℝ) ^ (1 + s / d) := by
    rw [inv_div, Real.div_rpow hNr.le ht.le]
  rw [e1, e2]
  field_simp
  ring

end PeriodicRiesz
