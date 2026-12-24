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

The limit (5) in the proof of Proposition 2 of J. Marzo, J. Ortega-Cerdà, *Expected Riesz energy of
some determinantal processes on flat tori*: for a bounded set `D` whose boundary has measure zero,
the normalized double sum of `|w - w'|^{-t}` over the points `w ≠ w'` of a lattice `L` in
`N^{1/d} D` tends to the energy of `D`. The lattice `L` is the dual lattice of the paper.

## Implementation notes

The points of `L` are compared with the integral through a bounded fundamental domain `P` of `L`
and the map `x ↦ [x] ∈ L` with `x - [x] ∈ P` (`exists_cells`). The sum for the kernel truncated at
distance `ε` tends to the truncated energy (`tendsto_sum_sum_of_continuous`), the part of the sum
near the diagonal is bounded uniformly in `N` (`exists_sum_norm_rpow_le`), and the truncated
energies tend to the energy of `D` by dominated convergence. The part near the diagonal is compared
with the integral over a full ball, not over `{|x - y| ≤ ε} ∩ D × D` as in the paper; see item 1.11
of `NOTEBOOK.md`.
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

/-- The energy for the measure `ν = |Λ| dx` is `|Λ|²` times the energy for the Lebesgue
measure. -/
theorem contEnergy_dualMeasure (D : Set (Euc d)) (t : ℝ) :
    contEnergy (dualMeasure L) D t =
      ZLattice.covolume L ^ 2 * ∫ x in D, ∫ y in D, ‖x - y‖ ^ (-t) := by
  simp only [contEnergy, dualMeasure, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (ZLattice.covolume_pos L volume).le, smul_eq_mul, integral_const_mul]
  ring

omit [IsZLattice ℝ L] in
/-- A dilation of a bounded set has finitely many points of a discrete subgroup. -/
theorem finite_inter_smul {D : Set (Euc d)} (hD : Bornology.IsBounded D) (r : ℝ) :
    ((L : Set (Euc d)) ∩ r • D).Finite := by
  have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
  have hc : IsClosed (L : Set (Euc d)) := L.toAddSubgroup.isClosed_of_discreteTopology
  rw [inter_comm]
  exact Metric.finite_isBounded_inter_isClosed (isDiscrete_iff_discreteTopology.2 ‹_›)
    (hD.smul₀ r) hc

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

/-- The scale `N^{-1/d}` is positive for `N ≥ 1`. -/
private lemma scale_pos (d : ℕ) {N : ℕ} (hN : 0 < N) : 0 < (N : ℝ) ^ (-(1 / (d : ℝ))) :=
  Real.rpow_pos_of_pos (by exact_mod_cast hN) _

/-- The scale `N^{-1/d}` is at most `1` for `N ≥ 1`. -/
private lemma scale_le_one (d : ℕ) {N : ℕ} (hN : 0 < N) : (N : ℝ) ^ (-(1 / (d : ℝ))) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (neg_nonpos.2 (by positivity))

/-- `(N^{-1/d})^d = N⁻¹`. -/
private lemma scale_pow (hd : 0 < d) (N : ℕ) :
    ((N : ℝ) ^ (-(1 / (d : ℝ)))) ^ d = (N : ℝ)⁻¹ := by
  rw [Real.rpow_neg (Nat.cast_nonneg N), one_div, inv_pow,
    Real.rpow_inv_natCast_pow (Nat.cast_nonneg N) hd.ne']

/-- The rounded point `h q(x/h)` is within `h ρ` of `x`. -/
private lemma norm_sub_round_le {q : Euc d → Euc d} {ρ : ℝ} (hρ : ∀ x, ‖x - q x‖ ≤ ρ) {h : ℝ}
    (hh : 0 < h) (x : Euc d) : ‖x - h • q (h⁻¹ • x)‖ ≤ h * ρ := by
  have : x - h • q (h⁻¹ • x) = h • (h⁻¹ • x - q (h⁻¹ • x)) := by
    rw [smul_sub, smul_inv_smul₀ hh.ne']
  rw [this, norm_smul, Real.norm_of_nonneg hh.le]
  exact mul_le_mul_of_nonneg_left (hρ _) hh.le

/-- If the rounded point is in a subset of the ball of radius `R`, then `|x| < R + ρ`. -/
private lemma norm_lt_of_round_mem {q : Euc d → Euc d} {ρ : ℝ} (hρ : ∀ x, ‖x - q x‖ ≤ ρ) {h : ℝ}
    (hh : 0 < h) (h1 : h ≤ 1) {D : Set (Euc d)} {R : ℝ} (hDR : D ⊆ ball 0 R) {x : Euc d}
    (hx : h • q (h⁻¹ • x) ∈ D) : ‖x‖ < R + ρ := by
  have h2 := (norm_sub_round_le hρ hh x).trans
    (mul_le_of_le_one_left ((norm_nonneg _).trans (hρ 0)) h1)
  have h3 := mem_ball_zero_iff.1 (hDR hx)
  have h4 := norm_le_norm_sub_add x (h • q (h⁻¹ • x))
  linarith

/-- The rounded points `h q(x/h)` tend to `x` when the scale `h` tends to `0`. -/
private lemma tendsto_round {q : Euc d → Euc d} {ρ : ℝ} (hρ : ∀ x, ‖x - q x‖ ≤ ρ) {h : ℕ → ℝ}
    (hh : ∀ᶠ N in atTop, 0 < h N) (h0 : Tendsto h atTop (𝓝 0)) (x : Euc d) :
    Tendsto (fun N ↦ h N • q ((h N)⁻¹ • x)) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (g := fun N ↦ h N * ρ) ?_
    (by simpa using h0.mul_const ρ)
  filter_upwards [hh] with N hN
  rw [norm_sub_rev]
  exact norm_sub_round_le hρ hN x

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
  have hpos : ∀ N, 0 < N → 0 < h N := fun N hN ↦ scale_pos d hN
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
      · have h3 : x ∈ ball (0 : Euc d) (R + ρ) := mem_ball_zero_iff.2
          (norm_lt_of_round_mem hρ (hpos N hN) (scale_le_one d hN) hDR hx)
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

/-- The function `(x, y) ↦ 𝟙_D(r x) 𝟙_D(r y) g(r x - r y)`; for `r x = h [x / h]` it is the step
function whose integral is the double sum over the lattice dilated by `h`. -/
private noncomputable def pairStep (D : Set (Euc d)) (g : Euc d → ℝ) (r : Euc d → Euc d)
    (p : Euc d × Euc d) : ℝ :=
  (D ×ˢ D).indicator (fun z ↦ g (z.1 - z.2)) (Prod.map r r p)

private lemma measurable_pairStep {D : Set (Euc d)} (hm : MeasurableSet D) {g : Euc d → ℝ}
    (hg : Continuous g) {r : Euc d → Euc d} (hr : Measurable r) : Measurable (pairStep D g r) :=
  ((hg.measurable.comp (measurable_fst.sub measurable_snd)).indicator (hm.prod hm)).comp
    (hr.prodMap hr)

/-- A continuous function is bounded on the differences of the points of a bounded set. -/
private lemma exists_norm_sub_le {D : Set (Euc d)} (hD : Bornology.IsBounded D) {g : Euc d → ℝ}
    (hg : Continuous g) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ D, ∀ y ∈ D, ‖g (x - y)‖ ≤ M := by
  obtain ⟨R, hR, hDR⟩ := hD.subset_ball_lt 0 0
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Euc d) (2 * R)).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨M, (norm_nonneg _).trans (hM 0 (mem_closedBall_self (by positivity))),
    fun x hx y hy ↦ hM _ (mem_closedBall_zero_iff.2 ?_)⟩
  have h1 := mem_ball_zero_iff.1 (hDR hx)
  have h2 := mem_ball_zero_iff.1 (hDR hy)
  have h3 := norm_sub_le x y
  linarith

/-- The step function is dominated by a constant on a product of balls. -/
private lemma norm_pairStep_le {D : Set (Euc d)} {g : Euc d → ℝ} {r : Euc d → Euc d} {R M : ℝ}
    (hr : ∀ x, r x ∈ D → ‖x‖ < R) (hM0 : 0 ≤ M) (hM : ∀ x ∈ D, ∀ y ∈ D, ‖g (x - y)‖ ≤ M)
    (p : Euc d × Euc d) :
    ‖pairStep D g r p‖ ≤ (ball (0 : Euc d) R ×ˢ ball (0 : Euc d) R).indicator (fun _ ↦ M) p := by
  by_cases h : Prod.map r r p ∈ D ×ˢ D
  · have hp : p ∈ ball (0 : Euc d) R ×ˢ ball (0 : Euc d) R :=
      ⟨mem_ball_zero_iff.2 (hr _ h.1), mem_ball_zero_iff.2 (hr _ h.2)⟩
    rw [pairStep, indicator_of_mem h, indicator_of_mem hp]
    exact hM _ h.1 _ h.2
  · rw [pairStep, indicator_of_notMem h, norm_zero]
    exact indicator_nonneg (fun _ _ ↦ hM0) _

private lemma integrable_indicator_ball_prod (R M : ℝ) :
    Integrable ((ball (0 : Euc d) R ×ˢ ball (0 : Euc d) R).indicator fun _ ↦ M)
      (volume.prod volume) := by
  refine (integrable_indicator_iff (measurableSet_ball.prod measurableSet_ball)).2
    (integrableOn_const ?_)
  rw [Measure.prod_prod]
  exact (ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top).ne

private lemma integrable_pairStep {D : Set (Euc d)} (hm : MeasurableSet D) {g : Euc d → ℝ}
    (hg : Continuous g) {r : Euc d → Euc d} (hrm : Measurable r) {R M : ℝ}
    (hr : ∀ x, r x ∈ D → ‖x‖ < R) (hM0 : 0 ≤ M) (hM : ∀ x ∈ D, ∀ y ∈ D, ‖g (x - y)‖ ≤ M) :
    Integrable (pairStep D g r) (volume.prod volume) :=
  (integrable_indicator_ball_prod R M).mono' (measurable_pairStep hm hg hrm).aestronglyMeasurable
    (Eventually.of_forall (norm_pairStep_le hr hM0 hM))

/-- If `r_N x → x`, the integrals of the step functions tend to `∫_D ∫_D g(x - y)`, when the
boundary of `D` has measure zero. -/
private lemma tendsto_integral_pairStep {D : Set (Euc d)} (hD : Bornology.IsBounded D)
    (hm : MeasurableSet D) (hf : volume (frontier D) = 0) {g : Euc d → ℝ} (hg : Continuous g)
    {r : ℕ → Euc d → Euc d} (hrm : ∀ N, Measurable (r N))
    (hr : ∀ x, Tendsto (fun N ↦ r N x) atTop (𝓝 x)) {R : ℝ}
    (hnear : ∀ᶠ N in atTop, ∀ x, r N x ∈ D → ‖x‖ < R) :
    Tendsto (fun N ↦ ∫ p, pairStep D g (r N) p ∂volume.prod volume) atTop
      (𝓝 (∫ x in D, ∫ y in D, g (x - y))) := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_sub_le hD hg
  have hgi : IntegrableOn (fun p : Euc d × Euc d ↦ g (p.1 - p.2)) (D ×ˢ D)
      (volume.prod volume) := by
    have hc : Continuous fun p : Euc d × Euc d ↦ g (p.1 - p.2) := by fun_prop
    exact (hc.continuousOn.integrableOn_compact
      (hD.isCompact_closure.prod hD.isCompact_closure)).mono_set
        (prod_mono subset_closure subset_closure)
  rw [← setIntegral_prod _ hgi, ← integral_indicator (hm.prod hm)]
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun N ↦ (measurable_pairStep hm hg (hrm N)).aestronglyMeasurable)
    (hnear.mono fun N hN ↦ Eventually.of_forall (norm_pairStep_le hN hM0 hM))
    (integrable_indicator_ball_prod R M) ?_
  have h0 := measure_eq_zero_iff_ae_notMem.1 hf
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h0,
    Measure.quasiMeasurePreserving_snd.ae h0] with p hp1 hp2
  have e1 := eventually_mem_iff_of_notMem_frontier hp1 (hr p.1)
  have e2 := eventually_mem_iff_of_notMem_frontier hp2 (hr p.2)
  by_cases hx : p ∈ D ×ˢ D
  · rw [indicator_of_mem hx]
    refine ((hg.tendsto _).comp ((hr p.1).sub (hr p.2))).congr' ?_
    filter_upwards [e1, e2] with N h1 h2
    have h : Prod.map (r N) (r N) p ∈ D ×ˢ D := ⟨h1.2 hx.1, h2.2 hx.2⟩
    exact (indicator_of_mem h fun z : Euc d × Euc d ↦ g (z.1 - z.2)).symm
  · rw [indicator_of_notMem hx]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [e1, e2] with N h1 h2
    have h : Prod.map (r N) (r N) p ∉ D ×ˢ D := fun h ↦ hx ⟨h1.1 h.1, h2.1 h.2⟩
    exact (indicator_of_notMem h fun z : Euc d × Euc d ↦ g (z.1 - z.2)).symm

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- The integral of the step function is the double sum over the points of the dilated lattice. -/
private lemma integral_pairStep {P : Set (Euc d)} {q : Euc d → Euc d} (hP : MeasurableSet P)
    (hPfin : volume P ≠ ∞) (hq : ∀ x, ∀ w ∈ L, q x = w ↔ x - w ∈ P) {h : ℝ} (hh : 0 < h)
    (S : Finset (Euc d)) (hS : ∀ w ∈ S, w ∈ L) {D : Set (Euc d)} (g : Euc d → ℝ)
    (hmem : ∀ x, h • q (h⁻¹ • x) ∈ D ↔ q (h⁻¹ • x) ∈ S)
    (hint : Integrable (pairStep D g fun x ↦ h • q (h⁻¹ • x)) (volume.prod volume)) :
    ∫ p, pairStep D g (fun x ↦ h • q (h⁻¹ • x)) p ∂volume.prod volume =
      (h ^ d * volume.real P) ^ 2 * ∑ w ∈ S, ∑ w' ∈ S, g (h • w - h • w') := by
  have hin : ∀ x, ∫ y, pairStep D g (fun x ↦ h • q (h⁻¹ • x)) (x, y) =
      if q (h⁻¹ • x) ∈ S then
        h ^ d * volume.real P * ∑ w' ∈ S, g (h • q (h⁻¹ • x) - h • w') else 0 := by
    intro x
    split_ifs with hx
    · rw [← integral_cells L hP hPfin hq hh S hS (fun w' ↦ g (h • q (h⁻¹ • x) - h • w'))]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      split_ifs with hy
      · exact indicator_of_mem (show (h • q (h⁻¹ • x), h • q (h⁻¹ • y)) ∈ D ×ˢ D from
          ⟨(hmem x).2 hx, (hmem y).2 hy⟩) _
      · exact indicator_of_notMem (s := D ×ˢ D) (fun h' ↦ hy ((hmem y).1 (mem_prod.1 h').2)) _
    · exact integral_eq_zero_of_ae (Eventually.of_forall fun y ↦
        indicator_of_notMem (s := D ×ˢ D) (fun h' ↦ hx ((hmem x).1 (mem_prod.1 h').1)) _)
  rw [integral_prod _ hint]
  simp only [hin]
  rw [integral_cells L hP hPfin hq hh S hS
    (fun w ↦ h ^ d * volume.real P * ∑ w' ∈ S, g (h • w - h • w')), ← Finset.mul_sum]
  ring

/-- The limit (5) for a continuous kernel `g`, with the diagonal included:
`N^{-2} ∑_{w, w' ∈ L ∩ N^{1/d} D} g(N^{-1/d} (w - w')) → |L|⁻² ∫_{D × D} g(x - y) dx dy`. -/
theorem tendsto_sum_sum_of_continuous (hd : 0 < d) {D : Set (Euc d)} (hD : Bornology.IsBounded D)
    (hm : MeasurableSet D) (hf : volume (frontier D) = 0) {κ : ℕ → Finset (Euc d)}
    (hκ : ∀ N w, w ∈ κ N ↔ w ∈ L ∧ w ∈ (N : ℝ) ^ (1 / (d : ℝ)) • D) {g : Euc d → ℝ}
    (hg : Continuous g) :
    Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹ *
        ∑ w ∈ κ N, ∑ w' ∈ κ N, g ((N : ℝ) ^ (-(1 / (d : ℝ))) • (w - w'))) atTop
      (𝓝 ((ZLattice.covolume L ^ 2)⁻¹ * ∫ x in D, ∫ y in D, g (x - y))) := by
  obtain ⟨P, q, ρ, hP, hqm, hqL, hq, hρ, _, hPfin, hPvol⟩ := exists_cells L
  obtain ⟨R, _, hDR⟩ := hD.subset_ball_lt 0 0
  obtain ⟨M, hM0, hM⟩ := exists_norm_sub_le hD hg
  set h : ℕ → ℝ := fun N ↦ (N : ℝ) ^ (-(1 / (d : ℝ))) with hh
  set r : ℕ → Euc d → Euc d := fun N x ↦ h N • q ((h N)⁻¹ • x) with hr
  have hrm : ∀ N, Measurable (r N) := fun N ↦ (hqm.comp (by fun_prop)).const_smul (h N)
  have hnear : ∀ N, 0 < N → ∀ x, r N x ∈ D → ‖x‖ < R + ρ := fun N hN x hx ↦
    norm_lt_of_round_mem hρ (scale_pos d hN) (scale_le_one d hN) hDR hx
  have hlim := tendsto_integral_pairStep hD hm hf hg hrm
    (tendsto_round hρ ((eventually_gt_atTop 0).mono fun N hN ↦ scale_pos d hN) (tendsto_scale hd))
    ((eventually_gt_atTop 0).mono hnear)
  have hFi : ∀ N, 0 < N → ∫ p, pairStep D g (r N) p ∂volume.prod volume =
      ((N : ℝ)⁻¹ * ZLattice.covolume L) ^ 2 *
        ∑ w ∈ κ N, ∑ w' ∈ κ N, g (h N • (w - w')) := by
    intro N hN
    have hmem : ∀ x, r N x ∈ D ↔ q ((h N)⁻¹ • x) ∈ κ N := fun x ↦ by
      rw [mem_kappa_iff L hκ hN]
      simp only [hqL, true_and, hr, hh]
    rw [integral_pairStep L hP hPfin hq (scale_pos d hN) (κ N) (fun w hw ↦ ((hκ N w).1 hw).1) g
      hmem (integrable_pairStep hm hg (hrm N) (hnear N hN) hM0 hM), hPvol]
    simp only [hh, scale_pow hd, smul_sub]
  refine (hlim.const_mul ((ZLattice.covolume L ^ 2)⁻¹)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hc := (ZLattice.covolume_pos L volume).ne'
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [hFi N hN]
  simp only [hh]
  field_simp

omit [IsZLattice ℝ L] in
/-- The nonzero points of a discrete subgroup are away from `0`. -/
private lemma exists_pos_le_norm : ∃ m > 0, ∀ w ∈ L, w ≠ 0 → m ≤ ‖w‖ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_discrete ({0} : Set L)) 0 rfl
  refine ⟨ε, hε, fun w hw hw0 ↦ le_of_not_gt fun hlt ↦ hw0 ?_⟩
  have : (⟨w, hw⟩ : L) ∈ ball (0 : L) ε := by
    rw [mem_ball_zero_iff]; exact hlt
  exact congrArg Subtype.val (mem_singleton_iff.1 (hball this))

omit [IsZLattice ℝ L] in
/-- The bound of `exists_sum_norm_rpow_le` for the points in a fixed ball: there are finitely many,
and they are away from `0`. -/
private lemma exists_sum_norm_rpow_le_of_norm_le {t : ℝ} (ht : 0 < t) (htd : t < d) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ) (S : Finset (Euc d)), 0 < R →
      (∀ w ∈ S, w ∈ L ∧ w ≠ 0 ∧ ‖w‖ ≤ R) → (∀ w ∈ S, ‖w‖ ≤ r) →
        ∑ w ∈ S, ‖w‖ ^ (-t) ≤ C * R ^ (d - t) := by
  obtain ⟨m, hm0, hm⟩ := exists_pos_le_norm L
  have hfin : ((L : Set (Euc d)) ∩ (1 : ℝ) • closedBall 0 r).Finite :=
    finite_inter_smul L isBounded_closedBall 1
  set M : ℝ := (hfin.toFinset.card : ℝ) with hM
  set C : ℝ := M * m ^ (-(d : ℝ)) with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, fun R S hR hS hr ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
  · rw [Finset.sum_empty]
    exact mul_nonneg hC0 (Real.rpow_nonneg hR.le _)
  have hw₀' := hS w₀ hw₀
  have hmR : m ≤ R := (hm w₀ hw₀'.1 hw₀'.2.1).trans hw₀'.2.2
  have hsub : S ⊆ hfin.toFinset := fun w hw ↦ by
    rw [Finite.mem_toFinset, one_smul]
    exact ⟨(hS w hw).1, mem_closedBall_zero_iff.2 (hr w hw)⟩
  have hterm : ∀ w ∈ S, ‖w‖ ^ (-t) ≤ m ^ (-t) := fun w hw ↦
    Real.rpow_le_rpow_of_nonpos hm0 (hm w (hS w hw).1 (hS w hw).2.1) (by linarith)
  calc ∑ w ∈ S, ‖w‖ ^ (-t) ≤ S.card • m ^ (-t) := Finset.sum_le_card_nsmul _ _ _ hterm
    _ ≤ M * m ^ (-t) := by
        rw [nsmul_eq_mul, hM]
        gcongr
    _ = C * m ^ ((d : ℝ) - t) := by
        rw [hC, mul_assoc, ← Real.rpow_add hm0]
        ring_nf
    _ ≤ C * R ^ ((d : ℝ) - t) := by
        have : (0 : ℝ) ≤ d - t := by linarith
        gcongr

/-- The bound of `exists_sum_norm_rpow_le` for the points far from `0`: each term is at most the
mean of `(3/2)^t |y|^{-t}` on the cell of the point, and the cells are disjoint. -/
private lemma exists_sum_norm_rpow_le_of_le_norm {t : ℝ} (ht : 0 < t) (htd : t < d) :
    ∃ r C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ) (S : Finset (Euc d)), 0 < R →
      (∀ w ∈ S, w ∈ L ∧ w ≠ 0 ∧ ‖w‖ ≤ R) → (∀ w ∈ S, r ≤ ‖w‖) →
        ∑ w ∈ S, ‖w‖ ^ (-t) ≤ C * R ^ (d - t) := by
  obtain ⟨P, q, ρ, hP, _, _, hq, _, hρP, hPfin, hPvol⟩ := exists_cells L
  have hfr : (finrank ℝ (Euc d) : ℝ) = d := by rw [finrank_euclideanSpace_fin]
  have hs : -(finrank ℝ (Euc d) : ℝ) < -t := by rw [hfr]; linarith
  have hcov : 0 < ZLattice.covolume L := ZLattice.covolume_pos L volume
  set V : ℝ := (d : ℝ) * volume.real (ball (0 : Euc d) 1) with hV
  have hdt : (0 : ℝ) < d - t := by linarith
  set C : ℝ := (3 / 2 : ℝ) ^ t * (ZLattice.covolume L)⁻¹ *
    (V * (2 ^ ((d : ℝ) - t) / (d - t))) with hC
  have hC0 : 0 ≤ C := by
    have : 0 ≤ (2 : ℝ) ^ ((d : ℝ) - t) / (d - t) := div_nonneg (by positivity) hdt.le
    positivity
  refine ⟨2 * ρ, C, hC0, fun R S hR hS hfar ↦ ?_⟩
  set cell : Euc d → Set (Euc d) := fun w ↦ (· - w) ⁻¹' P with hcell
  have hcm : ∀ w, MeasurableSet (cell w) := fun w ↦ hP.preimage (by fun_prop)
  have hcv : ∀ w, volume (cell w) = volume P := fun w ↦ by
    simp only [hcell, sub_eq_add_neg, measure_preimage_add_right]
  have hint : IntegrableOn (fun y : Euc d ↦ ‖y‖ ^ (-t)) (ball 0 (2 * R)) :=
    TauCeti.integrableOn_norm_rpow_ball hs
  have hgeo : ∀ w ∈ S, ∀ y ∈ cell w, y ∈ ball (0 : Euc d) (2 * R) ∧
      (3 / 2 : ℝ) ^ (-t) * ‖w‖ ^ (-t) ≤ ‖y‖ ^ (-t) := by
    intro w hw y hy
    obtain ⟨_, hw0, hwR⟩ := hS w hw
    have hwρ := hfar w hw
    have hy' : ‖y - w‖ ≤ ρ := hρP _ hy
    have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have h1 := norm_le_norm_sub_add y w
    have h2 := norm_le_norm_sub_add w y
    rw [norm_sub_rev] at h2
    have hyu : ‖y‖ ≤ 3 / 2 * ‖w‖ := by linarith
    have hyl : 0 < ‖y‖ := by linarith
    refine ⟨mem_ball_zero_iff.2 (by linarith), ?_⟩
    rw [← Real.mul_rpow (by norm_num) hwpos.le]
    exact Real.rpow_le_rpow_of_nonpos hyl hyu (by linarith)
  have hcellint : ∀ w ∈ S, (3 / 2 : ℝ) ^ (-t) * ‖w‖ ^ (-t) * ZLattice.covolume L ≤
      ∫ y in cell w, ‖y‖ ^ (-t) := by
    intro w hw
    have hle := setIntegral_mono_on (s := cell w)
      (f := fun _ ↦ (3 / 2 : ℝ) ^ (-t) * ‖w‖ ^ (-t)) (g := fun y ↦ ‖y‖ ^ (-t))
      (μ := volume) (integrableOn_const (by rw [hcv]; exact hPfin))
      (hint.mono_set fun y hy ↦ (hgeo w hw y hy).1) (hcm w) fun y hy ↦ (hgeo w hw y hy).2
    rwa [setIntegral_const, measureReal_def, hcv, ← measureReal_def, hPvol, smul_eq_mul,
      mul_comm] at hle
  have hdisj : (S : Set (Euc d)).Pairwise (Function.onFun Disjoint cell) := by
    intro w hw w' hw' hne
    refine Set.disjoint_left.2 fun y hy hy' ↦ hne ?_
    exact ((hq y w (hS w hw).1).2 hy).symm.trans ((hq y w' (hS w' hw').1).2 hy')
  have hsum : ∑ w ∈ S, ∫ y in cell w, ‖y‖ ^ (-t) ≤ ∫ y in ball (0 : Euc d) (2 * R),
      ‖y‖ ^ (-t) := by
    rw [← integral_biUnion_finset S (fun w _ ↦ hcm w) hdisj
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
      ((3 / 2 : ℝ) ^ (-t) * (∑ w ∈ S, ‖w‖ ^ (-t)) * ZLattice.covolume L) =
      ∑ w ∈ S, ‖w‖ ^ (-t) := by
    have : (ZLattice.covolume L)⁻¹ * ZLattice.covolume L = 1 := inv_mul_cancel₀ hcov.ne'
    linear_combination (∑ w ∈ S, ‖w‖ ^ (-t)) * ((3 / 2 : ℝ) ^ t * (3 / 2 : ℝ) ^ (-t)) * this +
      (∑ w ∈ S, ‖w‖ ^ (-t)) * h32
  rw [e] at key
  refine key.trans_eq ?_
  rw [hC]
  ring

/-- The part of the sum near the diagonal: `∑_{w ∈ L, 0 < |w| ≤ R} |w|^{-t} ≤ C R^{d-t}`. -/
theorem exists_sum_norm_rpow_le {t : ℝ} (ht : 0 < t) (htd : t < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ) (S : Finset (Euc d)), 0 < R →
      (∀ w ∈ S, w ∈ L ∧ w ≠ 0 ∧ ‖w‖ ≤ R) → ∑ w ∈ S, ‖w‖ ^ (-t) ≤ C * R ^ (d - t) := by
  obtain ⟨r, C₂, hC₂, hfar⟩ := exists_sum_norm_rpow_le_of_le_norm L ht htd
  obtain ⟨C₁, hC₁, hnear⟩ := exists_sum_norm_rpow_le_of_norm_le L ht htd r
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun R S hR hS ↦ ?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not S (fun w ↦ ‖w‖ < r), add_mul]
  refine add_le_add ?_ ?_
  · exact hnear R _ hR (fun w hw ↦ hS w (Finset.mem_filter.1 hw).1)
      fun w hw ↦ (Finset.mem_filter.1 hw).2.le
  · exact hfar R _ hR (fun w hw ↦ hS w (Finset.mem_filter.1 hw).1)
      fun w hw ↦ not_lt.1 (Finset.mem_filter.1 hw).2

/-- The truncated energies tend to the energy: `∫_{D × D} max(|x - y|, ε)^{-t} → ∫_{D × D}
|x - y|^{-t}` as `ε → 0`, by dominated convergence. -/
private lemma tendsto_integral_max_norm_sub_rpow {D : Set (Euc d)} (hD : Bornology.IsBounded D)
    (hm : MeasurableSet D) {t : ℝ} (ht : 0 < t) (htd : t < d) :
    Tendsto (fun ε : ℝ ↦ ∫ x in D, ∫ y in D, (max ‖x - y‖ ε) ^ (-t)) (𝓝[>] 0)
      (𝓝 (∫ x in D, ∫ y in D, ‖x - y‖ ^ (-t))) := by
  have : Nonempty (Fin d) := ⟨⟨0, by exact_mod_cast ht.trans htd⟩⟩
  have hint := integrableOn_norm_sub_rpow hD hm htd
  have hgi : ∀ ε : ℝ, 0 < ε → IntegrableOn
      (fun p : Euc d × Euc d ↦ (max ‖p.1 - p.2‖ ε) ^ (-t)) (D ×ˢ D) (volume.prod volume) :=
    fun ε hε ↦ by
      have hc : Continuous fun p : Euc d × Euc d ↦ (max ‖p.1 - p.2‖ ε) ^ (-t) :=
        Continuous.rpow_const (by fun_prop) fun p ↦ Or.inl (lt_max_of_lt_right hε).ne'
      exact (hc.continuousOn.integrableOn_compact
        (hD.isCompact_closure.prod hD.isCompact_closure)).mono_set
          (prod_mono subset_closure subset_closure)
  have hne : ∀ᵐ p : Euc d × Euc d ∂(volume.prod volume).restrict (D ×ˢ D), p.1 - p.2 ≠ 0 := by
    refine ae_restrict_of_ae ((Measure.ae_prod_iff_ae_ae ?_).2 (Eventually.of_forall fun x ↦ ?_))
    · exact (measurableSet_eq_fun (measurable_fst.sub measurable_snd) measurable_const).compl
    · filter_upwards [Measure.ae_ne volume x] with y hy
      exact sub_ne_zero.2 hy.symm
  have hlim : Tendsto (fun ε : ℝ ↦
      ∫ p in D ×ˢ D, (max ‖p.1 - p.2‖ ε) ^ (-t) ∂volume.prod volume) (𝓝[>] 0)
      (𝓝 (∫ p in D ×ˢ D, ‖p.1 - p.2‖ ^ (-t) ∂volume.prod volume)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun p ↦ ‖p.1 - p.2‖ ^ (-t)) ?_ ?_ hint ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hgi ε hε).aestronglyMeasurable
    · refine Eventually.of_forall fun ε ↦ ?_
      filter_upwards [hne] with p hp
      have hpos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 hp
      have h0 : 0 < max ‖p.1 - p.2‖ ε := lt_max_of_lt_left hpos
      rw [Real.norm_of_nonneg (Real.rpow_nonneg h0.le _)]
      exact Real.rpow_le_rpow_of_nonpos hpos (le_max_left _ _) (by linarith)
    · filter_upwards [hne] with p hp
      have hpos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 hp
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hpos)] with ε hε
      simp only [max_eq_left (le_of_lt hε)]
  rw [setIntegral_prod _ hint] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact setIntegral_prod _ (hgi ε hε)

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- The error made at one point `w` when the kernel is truncated at distance `ε` and the diagonal is
included, for the lattice dilated by `h`. The constant `C` is the one of
`exists_sum_norm_rpow_le`. -/
private lemma abs_sum_sub_sum_max_le {t C : ℝ} (ht : 0 < t) (hC0 : 0 ≤ C)
    (hC : ∀ (R : ℝ) (S : Finset (Euc d)), 0 < R →
      (∀ w ∈ S, w ∈ L ∧ w ≠ 0 ∧ ‖w‖ ≤ R) → ∑ w ∈ S, ‖w‖ ^ (-t) ≤ C * R ^ (d - t))
    {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) {S : Finset (Euc d)} (hS : ∀ w ∈ S, w ∈ L) {w : Euc d}
    (hw : w ∈ S) :
    |∑ w' ∈ S with w' ≠ w, ‖h • (w - w')‖ ^ (-t) -
        ∑ w' ∈ S, (max ‖h • (w - w')‖ ε) ^ (-t)| ≤
      ε ^ (-t) + C * ε ^ ((d : ℝ) - t) * (h ^ d)⁻¹ := by
  set g : Euc d → ℝ := fun z ↦ (max ‖z‖ ε) ^ (-t) with hg
  change |_ - ∑ w' ∈ S, g (h • (w - w'))| ≤ _
  set R : ℝ := ε / h with hR
  have hR0 : 0 < R := div_pos hε hh
  have hdiag : g (h • (w - w)) = ε ^ (-t) := by
    simp only [hg, sub_self, smul_zero, norm_zero, max_eq_right hε.le]
  have hsplit : ∑ w' ∈ S, g (h • (w - w')) =
      ε ^ (-t) + ∑ w' ∈ S with w' ≠ w, g (h • (w - w')) := by
    rw [Finset.filter_ne', ← hdiag]
    exact (Finset.add_sum_erase _ (fun w' ↦ g (h • (w - w'))) hw).symm
  set T := S.filter (fun w' ↦ w' ≠ w) with hT
  set near := T.filter (fun w' ↦ ‖w - w'‖ ≤ R) with hnear
  have hterm : ∀ w' ∈ T, 0 ≤ ‖h • (w - w')‖ ^ (-t) - g (h • (w - w')) ∧
      ‖h • (w - w')‖ ^ (-t) - g (h • (w - w')) ≤
        if ‖w - w'‖ ≤ R then h ^ (-t) * ‖w - w'‖ ^ (-t) else 0 := by
    intro w' hw'
    have hne : w - w' ≠ 0 := sub_ne_zero.2 (Finset.mem_filter.1 hw').2.symm
    have hz : ‖h • (w - w')‖ = h * ‖w - w'‖ := by
      rw [norm_smul, Real.norm_of_nonneg hh.le]
    have hzpos : 0 < h * ‖w - w'‖ := mul_pos hh (norm_pos_iff.2 hne)
    have hle : (max (h * ‖w - w'‖) ε) ^ (-t) ≤ (h * ‖w - w'‖) ^ (-t) :=
      Real.rpow_le_rpow_of_nonpos hzpos (le_max_left _ _) (by linarith)
    simp only [hg, hz]
    refine ⟨sub_nonneg.2 hle, ?_⟩
    split_ifs with hn
    · rw [← Real.mul_rpow hh.le (norm_nonneg _)]
      exact sub_le_self _ (Real.rpow_nonneg (le_max_of_le_right hε.le) _)
    · have : ε ≤ h * ‖w - w'‖ := by
        rw [not_le, hR, div_lt_iff₀ hh] at hn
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
    exact ⟨L.sub_mem (hS w hw) (hS w' hw'.1.1), sub_ne_zero.2 hw'.1.2.symm, hw'.2⟩
  have hscale : h ^ (-t) * (C * R ^ ((d : ℝ) - t)) = C * ε ^ ((d : ℝ) - t) * (h ^ d)⁻¹ := by
    have e : h ^ (-t) = (h ^ d)⁻¹ * h ^ ((d : ℝ) - t) := by
      rw [← Real.rpow_natCast h d, ← Real.rpow_neg hh.le, ← Real.rpow_add hh]
      congr 1
      ring
    have e2 : h ^ ((d : ℝ) - t) * R ^ ((d : ℝ) - t) = ε ^ ((d : ℝ) - t) := by
      rw [← Real.mul_rpow hh.le hR0.le, hR, mul_div_cancel₀ _ hh.ne']
    rw [e]
    linear_combination (C * (h ^ d)⁻¹) * e2
  have hdiff : ∑ w' ∈ T, (‖h • (w - w')‖ ^ (-t) - g (h • (w - w'))) ≤
      C * ε ^ ((d : ℝ) - t) * (h ^ d)⁻¹ := by
    refine (Finset.sum_le_sum fun w' hw' ↦ (hterm w' hw').2).trans ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum, ← hscale]
    exact mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hh.le _)
  have hdiff0 : 0 ≤ ∑ w' ∈ T, (‖h • (w - w')‖ ^ (-t) - g (h • (w - w'))) :=
    Finset.sum_nonneg fun w' hw' ↦ (hterm w' hw').1
  rw [Finset.sum_sub_distrib] at hdiff hdiff0
  have hε0 : 0 ≤ ε ^ (-t) := Real.rpow_nonneg hε.le _
  have : 0 ≤ C * ε ^ ((d : ℝ) - t) * (h ^ d)⁻¹ :=
    mul_nonneg (mul_nonneg hC0 (Real.rpow_nonneg hε.le _)) (by positivity)
  rw [hsplit, abs_le]
  constructor <;> linarith

/-- **The limit (5)**: for `0 < t < d`, `N^{-2} ∑_{w ≠ w' ∈ L ∩ N^{1/d} D} |N^{-1/d} (w - w')|^{-t}
→ |L|⁻² ∫_{D × D} |x - y|^{-t} dx dy`. -/
theorem tendsto_sum_sum_norm_rpow {D : Set (Euc d)} (hD : Bornology.IsBounded D)
    (hm : MeasurableSet D) (hf : volume (frontier D) = 0) {κ : ℕ → Finset (Euc d)}
    (hκ : ∀ N w, w ∈ κ N ↔ w ∈ L ∧ w ∈ (N : ℝ) ^ (1 / (d : ℝ)) • D) {t : ℝ} (ht : 0 < t)
    (htd : t < d) :
    Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹ * ∑ w ∈ κ N, ∑ w' ∈ κ N with w' ≠ w,
        ‖(N : ℝ) ^ (-(1 / (d : ℝ))) • (w - w')‖ ^ (-t)) atTop
      (𝓝 ((ZLattice.covolume L ^ 2)⁻¹ * ∫ x in D, ∫ y in D, ‖x - y‖ ^ (-t))) := by
  have hd : 0 < d := by exact_mod_cast ht.trans htd
  obtain ⟨C, hC0, hC⟩ := exists_sum_norm_rpow_le L ht htd
  set I : ℝ := ∫ x in D, ∫ y in D, ‖x - y‖ ^ (-t)
  set Iε : ℝ → ℝ := fun ε ↦ ∫ x in D, ∫ y in D, (max ‖x - y‖ ε) ^ (-t) with hIε
  set c : ℝ := (ZLattice.covolume L ^ 2)⁻¹
  set h : ℕ → ℝ := fun N ↦ (N : ℝ) ^ (-(1 / (d : ℝ))) with hh
  have hIlim : Tendsto Iε (𝓝[>] 0) (𝓝 I) := tendsto_integral_max_norm_sub_rpow hD hm ht htd
  -- the number of points divided by `N`
  have hcard := tendsto_card_div L hd hD hm hf hκ
  set q : ℝ := volume.real D / ZLattice.covolume L
  have : 0 ≤ q := div_nonneg measureReal_nonneg (ZLattice.covolume_pos L volume).le
  -- comparison of the two sums
  have hcomp : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, 0 < N →
      |((N : ℝ) ^ 2)⁻¹ * ∑ w ∈ κ N, ∑ w' ∈ κ N with w' ≠ w, ‖h N • (w - w')‖ ^ (-t) -
        ((N : ℝ) ^ 2)⁻¹ * ∑ w ∈ κ N, ∑ w' ∈ κ N, (max ‖h N • (w - w')‖ ε) ^ (-t)| ≤
      ((κ N).card : ℝ) / N * (ε ^ (-t) / N + C * ε ^ ((d : ℝ) - t)) := by
    intro ε hε N hN
    have hinner := fun w (hw : w ∈ κ N) ↦ abs_sum_sub_sum_max_le L ht hC0 hC (scale_pos d hN) hε
      (fun w hw ↦ ((hκ N w).1 hw).1) hw
    simp only [scale_pow hd, inv_inv] at hinner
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
  have h3 := tendsto_sum_sum_of_continuous L hd hD hm hf hκ (g := fun z ↦ (max ‖z‖ ε) ^ (-t))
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
  simp only [hh] at hb2 h5 h6 ⊢
  rw [abs_lt]
  constructor <;> linarith [hb2.1, hb2.2, h5.1, h5.2, h6.1, h6.2]

end PeriodicRiesz
