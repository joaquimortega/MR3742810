/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Potential.Lattice
public import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Riemann sums for the Riesz energy of a domain

The limit (5) in the proof of Proposition 2: for a bounded set `D` whose boundary has measure zero,
the normalized double sum of `|w - w'|^{-t}` over the points `w ≠ w'` of a lattice `L` in `N^{1/d}
D` tends to the energy of `D`. The lattice `L` is the dual lattice of the paper.

## Implementation notes

* The bounded fundamental domain of `L` and the map `x ↦ [x] ∈ L` with `x - [x]` in the domain are
  packaged in the private lemma `exists_cells`. Measurability of `x ↦ [x]` is immediate from the
  coordinate formula of `ZSpan.floor`.
* CORRECTION (NOTEBOOK): in the proof of Proposition 2 the paper bounds the part of the sum near the
  diagonal by the integral of the kernel over `{|x - y| ≤ ε} ∩ D × D`. This is not justified: the
  cells of the points near the boundary leave `D` and the distances may double. We compare instead
  with the integral over a full ball of larger radius (`exists_sum_norm_rpow_le`).
* SIMPLIFICATION: the convergence of the truncated energies to the energy of `D` is obtained by
  dominated convergence, without an explicit rate.
-/

public section

open MeasureTheory Metric Set Filter Module Topology Pointwise
open scoped ENNReal Real

namespace PeriodicRiesz

variable {d : ℕ} (L : Submodule ℤ (Euc d)) [DiscreteTopology L] [IsZLattice ℝ L]

/-- The kernel `|x - y|^{-t}`, `t < d`, is integrable on `D × D` for a bounded `D`. -/
theorem integrableOn_norm_sub_rpow {D : Set (Euc d)} (hD : Bornology.IsBounded D)
    (hm : MeasurableSet D) {t : ℝ} (ht : t < d) :
    IntegrableOn (fun p : Euc d × Euc d ↦ ‖p.1 - p.2‖ ^ (-t)) (D ×ˢ D) (volume.prod volume) := by
  obtain ⟨R, hR, hDR⟩ := hD.subset_ball_lt 0 0
  have hfr : (finrank ℝ (Euc d) : ℝ) = d := by rw [finrank_euclideanSpace_fin]
  have hs : -(finrank ℝ (Euc d) : ℝ) < -t := by rw [hfr]; linarith
  have hmeas : Measurable fun p : Euc d × Euc d ↦ ‖p.1 - p.2‖ ^ (-t) := by fun_prop
  have hfin : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.2 hD.measure_lt_top.ne
  rw [IntegrableOn, ← Measure.prod_restrict, integrable_prod_iff hmeas.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun x ↦
    TauCeti.integrableOn_norm_sub_rpow_of_isBounded hs hD x, ?_⟩
  refine Integrable.of_bound
    (hmeas.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
    ((finrank ℝ (Euc d) : ℝ) * volume.real (ball (0 : Euc d) 1) *
      ((2 * R) ^ ((finrank ℝ (Euc d) : ℝ) + -t) / ((finrank ℝ (Euc d) : ℝ) + -t))) ?_
  filter_upwards [ae_restrict_mem hm] with x hx
  have hsub : D ⊆ ball x (2 * R) := fun y hy ↦ by
    have h1 := hDR hx
    have h2 := hDR hy
    rw [mem_ball] at h1 h2 ⊢
    have := dist_triangle_right y x 0
    linarith
  have hnn : ∀ y : Euc d, 0 ≤ ‖x - y‖ ^ (-t) := fun y ↦ by positivity
  simp only [Real.norm_of_nonneg (hnn _)]
  rw [Real.norm_of_nonneg (integral_nonneg hnn),
    ← TauCeti.integral_norm_sub_rpow_ball (mu := volume) hs (by positivity : (0 : ℝ) ≤ 2 * R) x]
  exact setIntegral_mono_set (TauCeti.integrableOn_norm_sub_rpow_ball hs x)
    (Eventually.of_forall hnn) (Eventually.of_forall fun y hy ↦ hsub hy)

/-- A dilation of a bounded set has finitely many points of the lattice. -/
theorem finite_inter_smul {D : Set (Euc d)} (hD : Bornology.IsBounded D) (r : ℝ) :
    ((L : Set (Euc d)) ∩ r • D).Finite := by
  have := ZLattice.module_free ℝ L
  have := ZLattice.module_finite ℝ L
  let b := Module.Free.chooseBasis ℤ L
  have hspan : Submodule.span ℤ (range (b.ofZLatticeBasis ℝ L)) = L := b.ofZLatticeBasis_span ℝ L
  have h := ZSpan.setFinite_inter (b.ofZLatticeBasis ℝ L) (hD.smul₀ r)
  rw [hspan, inter_comm] at h
  exact h

/-- A bounded measurable fundamental domain `P` of `L`, with the map `q` sending a point to the
lattice point of its cell. -/
private lemma exists_cells :
    ∃ (P : Set (Euc d)) (q : Euc d → Euc d) (ρ : ℝ), MeasurableSet P ∧ Measurable q ∧
      (∀ x, q x ∈ L) ∧ (∀ x, ∀ w ∈ L, q x = w ↔ x - w ∈ P) ∧ (∀ x, ‖x - q x‖ ≤ ρ) ∧
      (∀ x ∈ P, ‖x‖ ≤ ρ) ∧ volume P ≠ ∞ ∧ volume.real P = ZLattice.covolume L := by
  have := ZLattice.module_free ℝ L
  have := ZLattice.module_finite ℝ L
  let b := Module.Free.chooseBasis ℤ L
  let B := b.ofZLatticeBasis ℝ L
  have hspan : Submodule.span ℤ (range B) = L := b.ofZLatticeBasis_span ℝ L
  have hfract : ∀ x, ZSpan.fract B x = x - (ZSpan.floor B x : Euc d) := fun _ ↦ rfl
  have hmem : ∀ x ∈ ZSpan.fundamentalDomain B, ZSpan.fract B x = x := fun x hx ↦
    ZSpan.fract_eq_self.2 hx
  refine ⟨ZSpan.fundamentalDomain B, fun x ↦ (ZSpan.floor B x : Euc d), ∑ i, ‖B i‖,
    ZSpan.fundamentalDomain_measurableSet B, ?_, fun x ↦ ?_, fun x w hw ↦ ?_,
    fun x ↦ ?_, fun x hx ↦ ?_, ?_, ?_⟩
  · have h : (fun x ↦ (ZSpan.floor B x : Euc d)) =
        fun x ↦ ∑ i, (⌊B.repr x i⌋ : ℝ) • B i := by
      funext x
      simp only [ZSpan.floor, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
        Basis.restrictScalars_apply, Int.cast_smul_eq_zsmul]
    rw [h]
    refine Finset.measurable_sum _ fun i _ ↦ Measurable.smul_const ?_ _
    exact measurable_from_top.comp
      (Int.measurable_floor.comp (B.coord i).continuous_of_finiteDimensional.measurable)
  · exact hspan.le (ZSpan.floor B x).property
  · have hw' : w ∈ Submodule.span ℤ (range B) := hspan.ge hw
    constructor
    · rintro rfl
      exact ZSpan.fract_mem_fundamentalDomain B x
    · intro h
      have h1 := ZSpan.fract_zSpan_add B (x - w) hw'
      rw [hmem _ h, add_sub_cancel, hfract] at h1
      exact sub_right_injective h1
  · exact ZSpan.norm_fract_le B x
  · simpa only [hmem x hx] using ZSpan.norm_fract_le B x
  · exact (ZSpan.fundamentalDomain_isBounded B).measure_lt_top.ne
  · exact (ZLattice.covolume_eq_measure_fundamentalDomain L volume
      (ZLattice.isAddFundamentalDomain b volume)).symm

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- The integral of a step function on the cells of the lattice dilated by `h`. -/
private lemma integral_cells {P : Set (Euc d)} {q : Euc d → Euc d} (hP : MeasurableSet P)
    (hPfin : volume P ≠ ∞) (hq : ∀ x, ∀ w ∈ L, q x = w ↔ x - w ∈ P) {h : ℝ} (hh : 0 < h)
    (S : Finset (Euc d)) (hS : ∀ w ∈ S, w ∈ L) (f : Euc d → ℝ) :
    ∫ x, (if q (h⁻¹ • x) ∈ S then f (q (h⁻¹ • x)) else 0) =
      h ^ d * volume.real P * ∑ w ∈ S, f w := by
  classical
  have hstep : (fun y ↦ if q y ∈ S then f (q y) else 0) =
      fun y ↦ ∑ w ∈ S, ((· - w) ⁻¹' P).indicator (fun _ ↦ f w) y := by
    funext y
    rw [← Finset.sum_ite_eq S (q y) f]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    simp only [indicator_apply, mem_preimage, hq y w (hS w hw)]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume
    (fun y ↦ if q y ∈ S then f (q y) else 0) hh.le, finrank_euclideanSpace_fin, hstep,
    integral_finsetSum, smul_eq_mul, mul_assoc, Finset.mul_sum (a := volume.real P)]
  · congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hv : volume ((· - w) ⁻¹' P) = volume P := by
      simp only [sub_eq_add_neg, measure_preimage_add_right]
    rw [integral_indicator_const _ (hP.preimage (by fun_prop)), smul_eq_mul, measureReal_def,
      measureReal_def, hv]
  · intro w _
    refine (integrable_indicator_iff (hP.preimage (by fun_prop))).2 (integrableOn_const ?_)
    simpa only [sub_eq_add_neg, measure_preimage_add_right] using hPfin

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- For `N ≥ 1`, membership in `κ N` in terms of the scale `N^{-1/d}`. -/
private lemma mem_kappa_iff {D : Set (Euc d)} {κ : ℕ → Finset (Euc d)}
    (hκ : ∀ N w, w ∈ κ N ↔ w ∈ L ∧ w ∈ (N : ℝ) ^ (1 / (d : ℝ)) • D) {N : ℕ} (hN : 0 < N)
    (w : Euc d) : w ∈ κ N ↔ w ∈ L ∧ (N : ℝ) ^ (-(1 / (d : ℝ))) • w ∈ D := by
  have h0 : (N : ℝ) ^ (1 / (d : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by exact_mod_cast hN) _).ne'
  rw [hκ, mem_smul_set_iff_inv_smul_mem₀ h0, Real.rpow_neg (Nat.cast_nonneg N)]

/-- The scale `N^{-1/d}` tends to `0`. -/
private lemma tendsto_scale (hd : 0 < d) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / (d : ℝ)))) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by positivity)).comp tendsto_natCast_atTop_atTop

/-- `(N^{-1/d})^d = N⁻¹`. -/
private lemma scale_pow (hd : 0 < d) (N : ℕ) :
    ((N : ℝ) ^ (-(1 / (d : ℝ)))) ^ d = (N : ℝ)⁻¹ := by
  have : (d : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N), neg_mul, one_div_mul_cancel this,
    Real.rpow_neg_one]

/-- The rounded points `h q(x/h)` tend to `x` when the scale `h` tends to `0`. -/
private lemma tendsto_round {q : Euc d → Euc d} {ρ : ℝ} (hρ : ∀ x, ‖x - q x‖ ≤ ρ) {h : ℕ → ℝ}
    (hh : ∀ᶠ N in atTop, 0 < h N) (h0 : Tendsto h atTop (𝓝 0)) (x : Euc d) :
    Tendsto (fun N ↦ h N • q ((h N)⁻¹ • x)) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (g := fun N ↦ h N * ρ) ?_
    (by simpa using h0.mul_const ρ)
  filter_upwards [hh] with N hN
  have : h N • q ((h N)⁻¹ • x) - x = -(h N • ((h N)⁻¹ • x - q ((h N)⁻¹ • x))) := by
    rw [smul_sub, smul_inv_smul₀ hN.ne', neg_sub]
  rw [this, norm_neg, norm_smul, Real.norm_of_nonneg hN.le]
  exact mul_le_mul_of_nonneg_left (hρ _) hN.le

/-- Outside the boundary of `D`, membership in `D` is stable under limits. -/
private lemma eventually_mem_iff_of_notMem_frontier {D : Set (Euc d)} {x : Euc d}
    (hx : x ∉ frontier D) {u : ℕ → Euc d} (hu : Tendsto u atTop (𝓝 x)) :
    ∀ᶠ N in atTop, u N ∈ D ↔ x ∈ D := by
  by_cases hi : x ∈ interior D
  · filter_upwards [hu.eventually (isOpen_interior.mem_nhds hi)] with N hN
    exact iff_of_true (interior_subset hN) (interior_subset hi)
  · have hc : x ∉ closure D := fun h ↦ hx ⟨h, hi⟩
    filter_upwards [hu.eventually (isClosed_closure.isOpen_compl.mem_nhds hc)] with N hN
    exact iff_of_false (fun h ↦ hN (subset_closure h)) (fun h ↦ hc (subset_closure h))

/-- `#(L ∩ N^{1/d} D) / N → |D| / |L|`. -/
theorem tendsto_card_div (hd : 0 < d) {D : Set (Euc d)} (hD : Bornology.IsBounded D)
    (hm : MeasurableSet D) (hf : volume (frontier D) = 0) {κ : ℕ → Finset (Euc d)}
    (hκ : ∀ N w, w ∈ κ N ↔ w ∈ L ∧ w ∈ (N : ℝ) ^ (1 / (d : ℝ)) • D) :
    Tendsto (fun N ↦ ((κ N).card : ℝ) / N) atTop (𝓝 (volume.real D / ZLattice.covolume L)) := by
  classical
  obtain ⟨P, q, ρ, hP, hqm, hqL, hq, hρ, _, hPfin, hPvol⟩ := exists_cells L
  obtain ⟨R, _, hDR⟩ := hD.subset_ball_lt 0 0
  set h : ℕ → ℝ := fun N ↦ (N : ℝ) ^ (-(1 / (d : ℝ))) with hh
  have hpos : ∀ N, 0 < N → 0 < h N := fun N hN ↦ Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  have hev : ∀ᶠ N in atTop, 0 < h N := (eventually_gt_atTop 0).mono hpos
  set F : ℕ → Euc d → ℝ := fun N x ↦
    D.indicator (fun _ ↦ 1) (h N • q ((h N)⁻¹ • x)) with hF
  have hint : ∀ N, 0 < N → ∫ x, F N x = ((κ N).card : ℝ) / N * ZLattice.covolume L := by
    intro N hN
    have hfun : F N = fun x ↦ if q ((h N)⁻¹ • x) ∈ κ N then (1 : ℝ) else 0 := by
      funext x
      simp only [hF, indicator_apply, mem_kappa_iff L hκ hN, hqL, true_and, hh]
    rw [hfun, integral_cells L hP hPfin hq (hpos N hN) (κ N) (fun w hw ↦ ((hκ N w).1 hw).1)
      (fun _ ↦ 1), hPvol, hh, scale_pow hd]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    ring
  have hlim : Tendsto (fun N ↦ ∫ x, F N x) atTop (𝓝 (∫ x, D.indicator (fun _ ↦ 1) x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      ((ball (0 : Euc d) (R + ρ)).indicator fun _ ↦ 1) (Eventually.of_forall fun N ↦ ?_) ?_
      ((integrable_indicator_iff measurableSet_ball).2
        (integrableOn_const measure_ball_lt_top.ne)) ?_
    · exact ((measurable_const.indicator hm).comp
        ((hqm.comp (by fun_prop)).const_smul (h N))).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with N hN
      refine Eventually.of_forall fun x ↦ ?_
      by_cases hx : h N • q ((h N)⁻¹ • x) ∈ D
      · have h1 : h N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN)
          (neg_nonpos.2 (by positivity))
        have h2 : ‖x - h N • q ((h N)⁻¹ • x)‖ ≤ ρ := by
          have e : x - h N • q ((h N)⁻¹ • x) = h N • ((h N)⁻¹ • x - q ((h N)⁻¹ • x)) := by
            rw [smul_sub, smul_inv_smul₀ (hpos N hN).ne']
          rw [e, norm_smul, Real.norm_of_nonneg (hpos N hN).le]
          exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (hρ _)
        have h3 : x ∈ ball (0 : Euc d) (R + ρ) := by
          have h4 := mem_ball_zero_iff.1 (hDR hx)
          have h5 := norm_le_norm_sub_add x (h N • q ((h N)⁻¹ • x))
          rw [mem_ball_zero_iff]
          linarith
        simp [hF, hx, h3]
      · simp only [hF, indicator_of_notMem hx, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ zero_le_one) _
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hf] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_mem_iff_of_notMem_frontier hx
        (tendsto_round hρ hev (tendsto_scale hd) x)] with N hN
      simp only [hF, indicator_apply, hN]
  rw [integral_indicator_const _ hm, smul_eq_mul, mul_one] at hlim
  have h2 := hlim.div_const (ZLattice.covolume L)
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [hint N hN, mul_div_cancel_right₀ _ (ZLattice.covolume_pos L volume).ne']

/-- The limit (5) for a bounded continuous kernel, with the diagonal included. -/
theorem tendsto_sum_sum_of_continuous (hd : 0 < d) {D : Set (Euc d)} (hD : Bornology.IsBounded D)
    (hm : MeasurableSet D) (hf : volume (frontier D) = 0) {κ : ℕ → Finset (Euc d)}
    (hκ : ∀ N w, w ∈ κ N ↔ w ∈ L ∧ w ∈ (N : ℝ) ^ (1 / (d : ℝ)) • D) {g : Euc d → ℝ}
    (hg : Continuous g) :
    Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹ *
        ∑ w ∈ κ N, ∑ w' ∈ κ N, g ((N : ℝ) ^ (-(1 / (d : ℝ))) • (w - w'))) atTop
      (𝓝 ((ZLattice.covolume L ^ 2)⁻¹ * ∫ x in D, ∫ y in D, g (x - y))) := by
  classical
  obtain ⟨P, q, ρ, hP, hqm, hqL, hq, hρ, _, hPfin, hPvol⟩ := exists_cells L
  obtain ⟨R, hR, hDR⟩ := hD.subset_ball_lt 0 0
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Euc d) (2 * R)).exists_bound_of_continuousOn
    hg.continuousOn
  have hM0 : 0 ≤ M :=
    (norm_nonneg _).trans (hM 0 (mem_closedBall_self (by positivity)))
  set h : ℕ → ℝ := fun N ↦ (N : ℝ) ^ (-(1 / (d : ℝ))) with hh
  have hpos : ∀ N, 0 < N → 0 < h N := fun N hN ↦ Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  have hev : ∀ᶠ N in atTop, 0 < h N := (eventually_gt_atTop 0).mono hpos
  set r : ℕ → Euc d → Euc d := fun N x ↦ h N • q ((h N)⁻¹ • x) with hr
  have hrm : ∀ N, Measurable (r N) := fun N ↦ (hqm.comp (by fun_prop)).const_smul (h N)
  set F : ℕ → Euc d × Euc d → ℝ := fun N p ↦
    if r N p.1 ∈ D ∧ r N p.2 ∈ D then g (r N p.1 - r N p.2) else 0 with hF
  set G : Euc d × Euc d → ℝ := fun p ↦ if p.1 ∈ D ∧ p.2 ∈ D then g (p.1 - p.2) else 0 with hG
  set B : Set (Euc d) := ball (0 : Euc d) (R + ρ) with hB
  set bd : Euc d × Euc d → ℝ := (B ×ˢ B).indicator fun _ ↦ M with hbd
  have hbdi : Integrable bd (volume.prod volume) := by
    refine (integrable_indicator_iff (measurableSet_ball.prod measurableSet_ball)).2
      (integrableOn_const ?_)
    rw [Measure.prod_prod]
    exact (ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top).ne
  have hFm : ∀ N, AEStronglyMeasurable (F N) (volume.prod volume) := fun N ↦ by
    have h1 : Measurable fun p : Euc d × Euc d ↦ r N p.1 := (hrm N).comp measurable_fst
    have h2 : Measurable fun p : Euc d × Euc d ↦ r N p.2 := (hrm N).comp measurable_snd
    exact (Measurable.ite ((h1 hm).inter (h2 hm)) (hg.measurable.comp (h1.sub h2))
      measurable_const).aestronglyMeasurable
  have hbound : ∀ᶠ N in atTop, ∀ᵐ p ∂volume.prod volume, ‖F N p‖ ≤ bd p := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    refine Eventually.of_forall fun p ↦ ?_
    have h1 : h N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN)
      (neg_nonpos.2 (by positivity))
    have hnear : ∀ x, r N x ∈ D → x ∈ B := fun x hx ↦ by
      have h2 : ‖x - r N x‖ ≤ ρ := by
        have e : x - r N x = h N • ((h N)⁻¹ • x - q ((h N)⁻¹ • x)) := by
          rw [smul_sub, smul_inv_smul₀ (hpos N hN).ne']
        rw [e, norm_smul, Real.norm_of_nonneg (hpos N hN).le]
        exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (hρ _)
      have h4 := mem_ball_zero_iff.1 (hDR hx)
      have h5 := norm_le_norm_sub_add x (r N x)
      rw [hB, mem_ball_zero_iff]
      linarith
    by_cases hx : r N p.1 ∈ D ∧ r N p.2 ∈ D
    · have hmem : p ∈ B ×ˢ B := ⟨hnear _ hx.1, hnear _ hx.2⟩
      simp only [hF, ite_eq_left hx, hbd, indicator_of_mem hmem]
      refine hM _ (mem_closedBall_zero_iff.2 ?_)
      have h6 := mem_ball_zero_iff.1 (hDR hx.1)
      have h7 := mem_ball_zero_iff.1 (hDR hx.2)
      have h8 := norm_sub_le (r N p.1) (r N p.2)
      linarith
    · simp only [hF, ite_eq_right hx, norm_zero]
      exact indicator_nonneg (fun _ _ ↦ hM0) _
  have hptw : ∀ᵐ p ∂volume.prod volume, Tendsto (fun N ↦ F N p) atTop (𝓝 (G p)) := by
    have h0 := measure_eq_zero_iff_ae_notMem.1 hf
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h0,
      Measure.quasiMeasurePreserving_snd.ae h0] with p hp1 hp2
    have t1 := tendsto_round hρ hev (tendsto_scale hd) p.1
    have t2 := tendsto_round hρ hev (tendsto_scale hd) p.2
    have e1 := eventually_mem_iff_of_notMem_frontier hp1 t1
    have e2 := eventually_mem_iff_of_notMem_frontier hp2 t2
    by_cases hx : p.1 ∈ D ∧ p.2 ∈ D
    · simp only [hG, ite_eq_left hx]
      refine ((hg.tendsto _).comp (t1.sub t2)).congr' ?_
      filter_upwards [e1, e2] with N h1 h2
      exact (ite_eq_left ⟨h1.2 hx.1, h2.2 hx.2⟩).symm
    · simp only [hG, ite_eq_right hx]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [e1, e2] with N h1 h2
      exact (ite_eq_right fun h ↦ hx ⟨h1.1 h.1, h2.1 h.2⟩).symm
  have hlim := tendsto_integral_filter_of_dominated_convergence bd
    (Eventually.of_forall hFm) hbound hbdi hptw
  have hGi : ∫ p, G p ∂volume.prod volume = ∫ x in D, ∫ y in D, g (x - y) := by
    have e : G = (D ×ˢ D).indicator fun p ↦ g (p.1 - p.2) := by
      funext p
      simp only [hG, indicator_apply, mem_prod]
    have hgi : IntegrableOn (fun p : Euc d × Euc d ↦ g (p.1 - p.2)) (D ×ˢ D)
        (volume.prod volume) := by
      have hc : Continuous fun p : Euc d × Euc d ↦ g (p.1 - p.2) := by fun_prop
      exact (hc.continuousOn.integrableOn_compact
        (hD.isCompact_closure.prod hD.isCompact_closure)).mono_set
          (prod_mono subset_closure subset_closure)
    rw [e, integral_indicator (hm.prod hm), setIntegral_prod _ hgi]
  have hFi : ∀ N, 0 < N → ∫ p, F N p ∂volume.prod volume =
      ((N : ℝ)⁻¹ * ZLattice.covolume L) ^ 2 *
        ∑ w ∈ κ N, ∑ w' ∈ κ N, g (h N • (w - w')) := by
    intro N hN
    have hmem : ∀ x, r N x ∈ D ↔ q ((h N)⁻¹ • x) ∈ κ N := fun x ↦ by
      rw [mem_kappa_iff L hκ hN]
      simp only [hqL, true_and, hr, hh]
    have hL : ∀ w ∈ κ N, w ∈ L := fun w hw ↦ ((hκ N w).1 hw).1
    have hFint : Integrable (F N) (volume.prod volume) := by
      refine hbdi.mono' (hFm N) ?_
      -- the bound holds for every `N ≥ 1`
      refine Eventually.of_forall fun p ↦ ?_
      have h1 : h N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN)
        (neg_nonpos.2 (by positivity))
      have hnear : ∀ x, r N x ∈ D → x ∈ B := fun x hx ↦ by
        have h2 : ‖x - r N x‖ ≤ ρ := by
          have e : x - r N x = h N • ((h N)⁻¹ • x - q ((h N)⁻¹ • x)) := by
            rw [smul_sub, smul_inv_smul₀ (hpos N hN).ne']
          rw [e, norm_smul, Real.norm_of_nonneg (hpos N hN).le]
          exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (hρ _)
        have h4 := mem_ball_zero_iff.1 (hDR hx)
        have h5 := norm_le_norm_sub_add x (r N x)
        rw [hB, mem_ball_zero_iff]
        linarith
      by_cases hx : r N p.1 ∈ D ∧ r N p.2 ∈ D
      · have hmem : p ∈ B ×ˢ B := ⟨hnear _ hx.1, hnear _ hx.2⟩
        simp only [hF, ite_eq_left hx, hbd, indicator_of_mem hmem]
        refine hM _ (mem_closedBall_zero_iff.2 ?_)
        have h6 := mem_ball_zero_iff.1 (hDR hx.1)
        have h7 := mem_ball_zero_iff.1 (hDR hx.2)
        have h8 := norm_sub_le (r N p.1) (r N p.2)
        linarith
      · simp only [hF, ite_eq_right hx, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ hM0) _
    have hin : ∀ x, ∫ y, F N (x, y) = if q ((h N)⁻¹ • x) ∈ κ N then
        h N ^ d * volume.real P *
          ∑ w' ∈ κ N, g (h N • q ((h N)⁻¹ • x) - h N • w') else 0 := by
      intro x
      by_cases hx : q ((h N)⁻¹ • x) ∈ κ N
      · rw [ite_eq_left hx, ← integral_cells L hP hPfin hq (hpos N hN) (κ N) hL
          (fun w' ↦ g (h N • q ((h N)⁻¹ • x) - h N • w'))]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        simp only [hF, (hmem x).2 hx, true_and, hmem y]
        rfl
      · rw [ite_eq_right hx]
        simp only [hF, hmem x, hx, false_and, ite_false, integral_zero]
    rw [integral_prod _ hFint]
    simp only [hin]
    rw [integral_cells L hP hPfin hq (hpos N hN) (κ N) hL
      (fun w ↦ h N ^ d * volume.real P * ∑ w' ∈ κ N, g (h N • w - h N • w')),
      hPvol, ← Finset.mul_sum, hh, scale_pow hd]
    simp only [smul_sub]
    ring
  rw [hGi] at hlim
  refine (hlim.const_mul ((ZLattice.covolume L ^ 2)⁻¹)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hc := (ZLattice.covolume_pos L volume).ne'
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [hFi N hN]
  simp only [hh]
  field_simp

/-- The part of the sum near the diagonal: `∑_{w ∈ L, 0 < |w| ≤ R} |w|^{-t} ≤ C R^{d-t}`. -/
theorem exists_sum_norm_rpow_le {t : ℝ} (ht : 0 < t) (htd : t < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ) (S : Finset (Euc d)), 0 < R →
      (∀ w ∈ S, w ∈ L ∧ w ≠ 0 ∧ ‖w‖ ≤ R) → ∑ w ∈ S, ‖w‖ ^ (-t) ≤ C * R ^ (d - t) := by
  classical
  obtain ⟨P, q, ρ, hP, _, _, hq, _, hρP, hPfin, hPvol⟩ := exists_cells L
  have hfr : (finrank ℝ (Euc d) : ℝ) = d := by rw [finrank_euclideanSpace_fin]
  have hs : -(finrank ℝ (Euc d) : ℝ) < -t := by rw [hfr]; linarith
  have hcov : 0 < ZLattice.covolume L := ZLattice.covolume_pos L volume
  obtain ⟨m, hm0, hm⟩ : ∃ m > 0, ∀ w ∈ L, w ≠ 0 → m ≤ ‖w‖ := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_discrete ({0} : Set L)) 0 rfl
    refine ⟨ε, hε, fun w hw hw0 ↦ le_of_not_gt fun hlt ↦ hw0 ?_⟩
    have : (⟨w, hw⟩ : L) ∈ ball (0 : L) ε := by
      rw [mem_ball_zero_iff]; exact hlt
    exact congrArg Subtype.val (mem_singleton_iff.1 (hball this))
  have hfin : ((L : Set (Euc d)) ∩ (1 : ℝ) • closedBall 0 (2 * ρ)).Finite :=
    finite_inter_smul L isBounded_closedBall 1
  set M : ℝ := (hfin.toFinset.card : ℝ) with hM
  set V : ℝ := (d : ℝ) * volume.real (ball (0 : Euc d) 1) with hV
  have hdt : (0 : ℝ) < d - t := by linarith
  set C₁ : ℝ := M * m ^ (-(d : ℝ)) with hC₁
  set C₂ : ℝ := (3 / 2 : ℝ) ^ t * (ZLattice.covolume L)⁻¹ *
    (V * (2 ^ ((d : ℝ) - t) / (d - t))) with hC₂
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hC₂0 : 0 ≤ C₂ := by
    have : 0 ≤ (2 : ℝ) ^ ((d : ℝ) - t) / (d - t) := div_nonneg (by positivity) hdt.le
    positivity
  refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun R S hR hS ↦ ?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not S (fun w ↦ ‖w‖ < 2 * ρ), add_mul]
  refine add_le_add ?_ ?_
  · rcases (S.filter fun w ↦ ‖w‖ < 2 * ρ).eq_empty_or_nonempty with h0 | ⟨w₀, hw₀⟩
    · rw [h0, Finset.sum_empty]
      positivity
    have hw₀' := hS w₀ (Finset.mem_filter.1 hw₀).1
    have hmR : m ≤ R := (hm w₀ hw₀'.1 hw₀'.2.1).trans hw₀'.2.2
    have hsub : (S.filter fun w ↦ ‖w‖ < 2 * ρ) ⊆ hfin.toFinset := fun w hw ↦ by
      rw [Finset.mem_filter] at hw
      rw [Finite.mem_toFinset, one_smul]
      exact ⟨(hS w hw.1).1, mem_closedBall_zero_iff.2 hw.2.le⟩
    have hterm : ∀ w ∈ S.filter (fun w ↦ ‖w‖ < 2 * ρ), ‖w‖ ^ (-t) ≤ m ^ (-t) := fun w hw ↦ by
      have h := hS w (Finset.mem_filter.1 hw).1
      exact Real.rpow_le_rpow_of_nonpos hm0 (hm w h.1 h.2.1) (by linarith)
    calc ∑ w ∈ S with ‖w‖ < 2 * ρ, ‖w‖ ^ (-t)
        ≤ (S.filter fun w ↦ ‖w‖ < 2 * ρ).card • m ^ (-t) := Finset.sum_le_card_nsmul _ _ _ hterm
      _ ≤ M * m ^ (-t) := by
          rw [nsmul_eq_mul, hM]
          gcongr
      _ = C₁ * m ^ ((d : ℝ) - t) := by
          rw [hC₁, mul_assoc, ← Real.rpow_add hm0]
          ring_nf
      _ ≤ C₁ * R ^ ((d : ℝ) - t) := by gcongr
  · set T := S.filter fun w ↦ ¬‖w‖ < 2 * ρ with hT
    set cell : Euc d → Set (Euc d) := fun w ↦ (· - w) ⁻¹' P with hcell
    have hcm : ∀ w, MeasurableSet (cell w) := fun w ↦ hP.preimage (by fun_prop)
    have hcv : ∀ w, volume (cell w) = volume P := fun w ↦ by
      simp only [hcell, sub_eq_add_neg, measure_preimage_add_right]
    have hint : IntegrableOn (fun y : Euc d ↦ ‖y‖ ^ (-t)) (ball 0 (2 * R)) :=
      TauCeti.integrableOn_norm_rpow_ball hs
    have hgeo : ∀ w ∈ T, ∀ y ∈ cell w, y ∈ ball (0 : Euc d) (2 * R) ∧
        (3 / 2 : ℝ) ^ (-t) * ‖w‖ ^ (-t) ≤ ‖y‖ ^ (-t) := by
      intro w hw y hy
      rw [hT, Finset.mem_filter, not_lt] at hw
      obtain ⟨_, hw0, hwR⟩ := hS w hw.1
      have hy' : ‖y - w‖ ≤ ρ := hρP _ hy
      have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
      have h1 := norm_le_norm_sub_add y w
      have h2 := norm_le_norm_sub_add w y
      rw [norm_sub_rev] at h2
      have hyu : ‖y‖ ≤ 3 / 2 * ‖w‖ := by linarith [hw.2]
      have hyl : 0 < ‖y‖ := by linarith [hw.2]
      refine ⟨mem_ball_zero_iff.2 (by linarith), ?_⟩
      rw [← Real.mul_rpow (by norm_num) hwpos.le]
      exact Real.rpow_le_rpow_of_nonpos hyl hyu (by linarith)
    have hcellint : ∀ w ∈ T, (3 / 2 : ℝ) ^ (-t) * ‖w‖ ^ (-t) * ZLattice.covolume L ≤
        ∫ y in cell w, ‖y‖ ^ (-t) := by
      intro w hw
      have hle := setIntegral_mono_on (s := cell w)
        (f := fun _ ↦ (3 / 2 : ℝ) ^ (-t) * ‖w‖ ^ (-t)) (g := fun y ↦ ‖y‖ ^ (-t))
        (μ := volume) (integrableOn_const (by rw [hcv]; exact hPfin))
        (hint.mono_set fun y hy ↦ (hgeo w hw y hy).1) (hcm w) fun y hy ↦ (hgeo w hw y hy).2
      rwa [setIntegral_const, measureReal_def, hcv, ← measureReal_def, hPvol, smul_eq_mul,
        mul_comm] at hle
    have hdisj : (T : Set (Euc d)).Pairwise (Function.onFun Disjoint cell) := by
      intro w hw w' hw' hne
      refine Set.disjoint_left.2 fun y hy hy' ↦ hne ?_
      have h1 := (hq y w (hS w (Finset.mem_filter.1 hw).1).1).2 hy
      have h2 := (hq y w' (hS w' (Finset.mem_filter.1 hw').1).1).2 hy'
      exact h1.symm.trans h2
    have hsum : ∑ w ∈ T, ∫ y in cell w, ‖y‖ ^ (-t) ≤ ∫ y in ball (0 : Euc d) (2 * R),
        ‖y‖ ^ (-t) := by
      rw [← integral_biUnion_finset T (fun w _ ↦ hcm w) hdisj
        fun w hw ↦ hint.mono_set fun y hy ↦ (hgeo w hw y hy).1]
      refine setIntegral_mono_set hint (Eventually.of_forall fun y ↦ by positivity) ?_
      exact Eventually.of_forall fun y hy ↦ (iUnion₂_subset fun w hw y hy ↦ (hgeo w hw y hy).1) hy
    have hball : ∫ y in ball (0 : Euc d) (2 * R), ‖y‖ ^ (-t) =
        V * (2 ^ ((d : ℝ) - t) / (d - t)) * R ^ ((d : ℝ) - t) := by
      rw [TauCeti.integral_norm_rpow_ball hs (by positivity), hfr, ← sub_eq_add_neg,
        Real.mul_rpow (by norm_num) hR.le, hV]
      ring
    have htot := (Finset.sum_le_sum hcellint).trans (hsum.trans_eq hball)
    rw [← Finset.sum_mul, ← Finset.mul_sum] at htot
    have h32 : (3 / 2 : ℝ) ^ t * (3 / 2 : ℝ) ^ (-t) = 1 := by
      rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
    have key := mul_le_mul_of_nonneg_left htot
      (show 0 ≤ (3 / 2 : ℝ) ^ t * (ZLattice.covolume L)⁻¹ by positivity)
    have e : (3 / 2 : ℝ) ^ t * (ZLattice.covolume L)⁻¹ *
        ((3 / 2 : ℝ) ^ (-t) * (∑ w ∈ T, ‖w‖ ^ (-t)) * ZLattice.covolume L) =
        ∑ w ∈ T, ‖w‖ ^ (-t) := by
      have : (ZLattice.covolume L)⁻¹ * ZLattice.covolume L = 1 := inv_mul_cancel₀ hcov.ne'
      linear_combination (∑ w ∈ T, ‖w‖ ^ (-t)) * ((3 / 2 : ℝ) ^ t * (3 / 2 : ℝ) ^ (-t)) * this +
        (∑ w ∈ T, ‖w‖ ^ (-t)) * h32
    rw [e] at key
    refine key.trans_eq ?_
    rw [hC₂]
    ring

/-- **The limit (5)**: for `0 < t < d`, `N^{-2} ∑_{w ≠ w' ∈ L ∩ N^{1/d} D} |N^{-1/d} (w - w')|^{-t}
→ |L|⁻² ∫_{D × D} |x - y|^{-t} dx dy`. -/
theorem tendsto_sum_sum_norm_rpow {D : Set (Euc d)} (hD : Bornology.IsBounded D)
    (hm : MeasurableSet D) (hf : volume (frontier D) = 0) {κ : ℕ → Finset (Euc d)}
    (hκ : ∀ N w, w ∈ κ N ↔ w ∈ L ∧ w ∈ (N : ℝ) ^ (1 / (d : ℝ)) • D) {t : ℝ} (ht : 0 < t)
    (htd : t < d) :
    Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹ * ∑ w ∈ κ N, ∑ w' ∈ κ N with w' ≠ w,
        ‖(N : ℝ) ^ (-(1 / (d : ℝ))) • (w - w')‖ ^ (-t)) atTop
      (𝓝 ((ZLattice.covolume L ^ 2)⁻¹ * ∫ x in D, ∫ y in D, ‖x - y‖ ^ (-t))) := by
  classical
  have hd : 0 < d := by exact_mod_cast ht.trans htd
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨C, hC0, hC⟩ := exists_sum_norm_rpow_le L ht htd
  set I : ℝ := ∫ x in D, ∫ y in D, ‖x - y‖ ^ (-t)
  set g : ℝ → Euc d → ℝ := fun ε z ↦ (max ‖z‖ ε) ^ (-t) with hg
  set Iε : ℝ → ℝ := fun ε ↦ ∫ x in D, ∫ y in D, g ε (x - y) with hIε
  set c : ℝ := (ZLattice.covolume L ^ 2)⁻¹ with hc
  set h : ℕ → ℝ := fun N ↦ (N : ℝ) ^ (-(1 / (d : ℝ))) with hh
  -- the truncated energies tend to the energy
  have hIlim : Tendsto Iε (𝓝[>] 0) (𝓝 I) := by
    have hint := integrableOn_norm_sub_rpow hD hm htd
    have hgi : ∀ ε, 0 < ε → IntegrableOn (fun p : Euc d × Euc d ↦ g ε (p.1 - p.2)) (D ×ˢ D)
        (volume.prod volume) := fun ε hε ↦ by
      have hc' : Continuous fun p : Euc d × Euc d ↦ g ε (p.1 - p.2) :=
        Continuous.rpow_const (by fun_prop) fun p ↦ Or.inl (lt_max_of_lt_right hε).ne'
      exact (hc'.continuousOn.integrableOn_compact
        (hD.isCompact_closure.prod hD.isCompact_closure)).mono_set
          (prod_mono subset_closure subset_closure)
    have hne : ∀ᵐ p : Euc d × Euc d ∂(volume.prod volume).restrict (D ×ˢ D), p.1 - p.2 ≠ 0 := by
      refine ae_restrict_of_ae ((Measure.ae_prod_iff_ae_ae ?_).2 (Eventually.of_forall fun x ↦ ?_))
      · exact (measurableSet_eq_fun (measurable_fst.sub measurable_snd) measurable_const).compl
      · filter_upwards [Measure.ae_ne volume x] with y hy
        exact sub_ne_zero.2 hy.symm
    have hlim : Tendsto (fun ε ↦ ∫ p in D ×ˢ D, g ε (p.1 - p.2) ∂volume.prod volume) (𝓝[>] 0)
        (𝓝 (∫ p in D ×ˢ D, ‖p.1 - p.2‖ ^ (-t) ∂volume.prod volume)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun p ↦ ‖p.1 - p.2‖ ^ (-t)) ?_ ?_ hint ?_
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact (hgi ε hε).aestronglyMeasurable
      · refine Eventually.of_forall fun ε ↦ ?_
        filter_upwards [hne] with p hp
        have hpos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 hp
        have h0 : 0 < max ‖p.1 - p.2‖ ε := lt_max_of_lt_left hpos
        simp only [hg]
        rw [Real.norm_of_nonneg (Real.rpow_nonneg h0.le _)]
        exact Real.rpow_le_rpow_of_nonpos hpos (le_max_left _ _) (by linarith)
      · filter_upwards [hne] with p hp
        have hpos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 hp
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hpos)] with ε hε
        simp only [hg, max_eq_left (le_of_lt hε)]
    rw [setIntegral_prod _ hint] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact setIntegral_prod _ (hgi ε hε)
  -- the number of points divided by `N`
  have hcard := tendsto_card_div L hd hD hm hf hκ
  set q : ℝ := volume.real D / ZLattice.covolume L
  have : 0 ≤ q := div_nonneg measureReal_nonneg (ZLattice.covolume_pos L volume).le
  -- comparison of the two sums
  have hcomp : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, 0 < N →
      |((N : ℝ) ^ 2)⁻¹ * ∑ w ∈ κ N, ∑ w' ∈ κ N with w' ≠ w, ‖h N • (w - w')‖ ^ (-t) -
        ((N : ℝ) ^ 2)⁻¹ * ∑ w ∈ κ N, ∑ w' ∈ κ N, g ε (h N • (w - w'))| ≤
      ((κ N).card : ℝ) / N * (ε ^ (-t) / N + C * ε ^ ((d : ℝ) - t)) := by
    intro ε hε N hN
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have hhN : 0 < h N := Real.rpow_pos_of_pos hNr _
    set R : ℝ := ε / h N with hR
    have hR0 : 0 < R := div_pos hε hhN
    have hinner : ∀ w ∈ κ N,
        |∑ w' ∈ κ N with w' ≠ w, ‖h N • (w - w')‖ ^ (-t) -
          ∑ w' ∈ κ N, g ε (h N • (w - w'))| ≤ ε ^ (-t) + C * ε ^ ((d : ℝ) - t) * N := by
      intro w hw
      have hdiag : g ε (h N • (w - w)) = ε ^ (-t) := by
        simp only [hg, sub_self, smul_zero, norm_zero, max_eq_right hε.le]
      have hsplit : ∑ w' ∈ κ N, g ε (h N • (w - w')) =
          ε ^ (-t) + ∑ w' ∈ κ N with w' ≠ w, g ε (h N • (w - w')) := by
        rw [Finset.filter_ne', ← hdiag]
        exact (Finset.add_sum_erase _ (fun w' ↦ g ε (h N • (w - w'))) hw).symm
      set T := (κ N).filter (fun w' ↦ w' ≠ w) with hT
      set near := T.filter (fun w' ↦ ‖w - w'‖ ≤ R) with hnear
      have hterm : ∀ w' ∈ T, 0 ≤ ‖h N • (w - w')‖ ^ (-t) - g ε (h N • (w - w')) ∧
          ‖h N • (w - w')‖ ^ (-t) - g ε (h N • (w - w')) ≤
            if ‖w - w'‖ ≤ R then h N ^ (-t) * ‖w - w'‖ ^ (-t) else 0 := by
        intro w' hw'
        have hne : w - w' ≠ 0 := sub_ne_zero.2 (Finset.mem_filter.1 hw').2.symm
        have hz : ‖h N • (w - w')‖ = h N * ‖w - w'‖ := by
          rw [norm_smul, Real.norm_of_nonneg hhN.le]
        have hzpos : 0 < h N * ‖w - w'‖ := mul_pos hhN (norm_pos_iff.2 hne)
        have hle : (max (h N * ‖w - w'‖) ε) ^ (-t) ≤ (h N * ‖w - w'‖) ^ (-t) :=
          Real.rpow_le_rpow_of_nonpos hzpos (le_max_left _ _) (by linarith)
        simp only [hg, hz]
        refine ⟨sub_nonneg.2 hle, ?_⟩
        split_ifs with hn
        · rw [← Real.mul_rpow hhN.le (norm_nonneg _)]
          exact sub_le_self _ (Real.rpow_nonneg (le_max_of_le_right hε.le) _)
        · have : ε ≤ h N * ‖w - w'‖ := by
            rw [not_le, hR, div_lt_iff₀ hhN] at hn
            linarith
          rw [max_eq_left this, sub_self]
      have hsum : ∑ w' ∈ near, ‖w - w'‖ ^ (-t) ≤ C * R ^ ((d : ℝ) - t) := by
        have himg : ∑ w' ∈ near, ‖w - w'‖ ^ (-t) =
            ∑ u ∈ near.image (fun w' ↦ w - w'), ‖u‖ ^ (-t) := by
          rw [Finset.sum_image fun a _ b _ hab ↦ sub_right_injective hab]
        rw [himg]
        refine hC R _ hR0 fun u hu ↦ ?_
        obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hu
        rw [hnear, Finset.mem_filter, hT, Finset.mem_filter] at hw'
        exact ⟨L.sub_mem ((hκ N w).1 hw).1 ((hκ N w').1 hw'.1.1).1,
          sub_ne_zero.2 hw'.1.2.symm, hw'.2⟩
      have hscale : h N ^ (-t) * (C * R ^ ((d : ℝ) - t)) = C * ε ^ ((d : ℝ) - t) * N := by
        have hhd : h N ^ (-(d : ℝ)) = N := by
          rw [Real.rpow_neg hhN.le, Real.rpow_natCast, hh, scale_pow hd, inv_inv]
        have e : h N ^ (-t) = (N : ℝ) * h N ^ ((d : ℝ) - t) := by
          rw [← hhd, ← Real.rpow_add hhN]
          congr 1
          ring
        have e2 : h N ^ ((d : ℝ) - t) * R ^ ((d : ℝ) - t) = ε ^ ((d : ℝ) - t) := by
          rw [← Real.mul_rpow hhN.le hR0.le, hR, mul_div_cancel₀ _ hhN.ne']
        rw [e]
        linear_combination (C * (N : ℝ)) * e2
      have hdiff : ∑ w' ∈ T, (‖h N • (w - w')‖ ^ (-t) - g ε (h N • (w - w'))) ≤
          C * ε ^ ((d : ℝ) - t) * N := by
        refine (Finset.sum_le_sum fun w' hw' ↦ (hterm w' hw').2).trans ?_
        rw [← Finset.sum_filter, ← Finset.mul_sum, ← hscale]
        exact mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hhN.le _)
      have hdiff0 : 0 ≤ ∑ w' ∈ T, (‖h N • (w - w')‖ ^ (-t) - g ε (h N • (w - w'))) :=
        Finset.sum_nonneg fun w' hw' ↦ (hterm w' hw').1
      rw [Finset.sum_sub_distrib] at hdiff hdiff0
      have hε0 : 0 ≤ ε ^ (-t) := Real.rpow_nonneg hε.le _
      rw [hsplit, abs_le]
      constructor <;> linarith
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_card_nsmul _ _ _ hinner)) (by positivity)).trans_eq ?_
    rw [nsmul_eq_mul]
    field_simp
  -- conclusion
  rw [Metric.tendsto_nhds]
  intro η hη
  have : 0 ≤ c := by positivity
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), dist (c * Iε ε) (c * I) < η / 4 :=
    Metric.tendsto_nhds.1 (hIlim.const_mul c) _ (by positivity)
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (q + 1) * (C * ε ^ ((d : ℝ) - t)) < η / 4 := by
    have hdt : (0 : ℝ) < d - t := by linarith
    have : Tendsto (fun ε : ℝ ↦ (q + 1) * (C * ε ^ ((d : ℝ) - t))) (𝓝 0) (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 ((d : ℝ) - t)
        (Or.inr hdt.le)).tendsto.const_mul C).const_mul (q + 1)
      rwa [Real.zero_rpow hdt.ne', mul_zero, mul_zero] at this
    exact (this.mono_left nhdsWithin_le_nhds).eventually_lt_const (by positivity)
  obtain ⟨ε, ⟨hε1, hε2⟩, hε⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  have h3 := tendsto_sum_sum_of_continuous L hd hD hm hf hκ (g := g ε)
    (Continuous.rpow_const (by fun_prop) fun z ↦ Or.inl (lt_max_of_lt_right hε).ne')
  have h4 : ∀ᶠ N : ℕ in atTop, (q + 1) * (ε ^ (-t) / N) < η / 4 := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (ε ^ (-t))).const_mul (q + 1)
    rw [mul_zero] at this
    exact this.eventually_lt_const (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 h3 (η / 4) (by positivity), h4,
    hcard.eventually_le_const (lt_add_one q), eventually_gt_atTop 0] with N hN3 hN4 hNq hN
  have hb := hcomp ε hε N hN
  have hb' : ((κ N).card : ℝ) / N * (ε ^ (-t) / N + C * ε ^ ((d : ℝ) - t)) ≤
      (q + 1) * (ε ^ (-t) / N + C * ε ^ ((d : ℝ) - t)) := by
    refine mul_le_mul_of_nonneg_right hNq (add_nonneg ?_ ?_)
    · exact div_nonneg (Real.rpow_nonneg hε.le _) (Nat.cast_nonneg _)
    · exact mul_nonneg hC0 (Real.rpow_nonneg hε.le _)
  rw [Real.dist_eq] at hN3 hε1 ⊢
  have hb2 := abs_le.1 (hb.trans hb')
  have h5 := abs_lt.1 hN3
  have h6 := abs_lt.1 hε1
  simp only [hIε] at h6 hε2 ⊢
  simp only [hh, hc] at hb2 h5 h6 ⊢
  rw [abs_lt]
  constructor <;> linarith [hb2.1, hb2.2, h5.1, h5.2, h6.1, h6.2]

end PeriodicRiesz
