/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Defs

/-!
# Riesz's rearrangement inequality on the line, for an interval

For sets `A`, `B` of finite measure of `ℝ` and the kernel `𝟙_{|x - y| < c}`, the double integral
does not decrease when `A` and `B` are replaced by the centred intervals with the same measure.

## Implementation notes

With `ψ y = |A ∩ (y - c, y + c)|`, `m t = |{ψ > t}|` and `m' t` the same for the centred interval,
the left side is at most `∫ min |B| (m t) dt` and the right side is `∫ min |B| (m' t) dt`.

SIMPLIFICATION: the last step (`setLIntegral_min_le`) stays in `ℝ≥0∞` and splits
`m = min β m + (m - β)`, with `t₀ = sup ({0} ∪ {t | m' t < m t})`; no signed differences.
The integrals `∫ m = ∫ m' = 2 c |A|` come from Tonelli, and `ψ` is not shown to vanish at infinity:
`|{ψ > t}| < ∞` already gives points with `ψ ≤ t` on both sides.
-/

public section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal Real

namespace PeriodicRiesz

/-- Tonelli: the measure of `S ∩ ball x c`, integrated over `x`, is `2 c |S|`. -/
private theorem lintegral_volume_inter_ball {S : Set ℝ} (hS : MeasurableSet S) (c : ℝ) :
    ∫⁻ x, volume (S ∩ ball x c) = volume S * ENNReal.ofReal (2 * c) := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.2 ∈ S ∧ dist p.2 p.1 < c} :=
    (measurable_snd hS).inter
      (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)
  have h := Measure.prod_apply (μ := volume) (ν := volume) hm
  rw [Measure.prod_apply_symm hm] at h
  have h1 : ∀ y, volume ((fun x ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | p.2 ∈ S ∧ dist p.2 p.1 < c}) =
      S.indicator (fun _ ↦ ENNReal.ofReal (2 * c)) y := by
    intro y
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy, ← Real.volume_ball y c]
      congr 1
      ext x
      simp [hy, dist_comm]
    · simp [hy]
  simp only [h1] at h
  rw [lintegral_indicator_const hS, mul_comm] at h
  exact h.symm

/-- The function `y ↦ |A ∩ (y - c, y + c)|` is measurable. -/
private theorem measurable_volume_inter_ball {A : Set ℝ} (hA : MeasurableSet A) (c : ℝ) :
    Measurable fun y : ℝ ↦ volume (A ∩ ball y c) := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.2 ∈ A ∧ dist p.2 p.1 < c} :=
    (measurable_snd hA).inter
      (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)
  exact measurable_measure_prodMk_left (ν := volume) hm

/-- Tonelli: the interaction of `A` and `B` is symmetric. -/
private theorem setLIntegral_volume_inter_ball_comm {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (c : ℝ) :
    ∫⁻ x in A, volume (B ∩ ball x c) = ∫⁻ y in B, volume (A ∩ ball y c) := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 ∈ A ∧ p.2 ∈ B ∧ dist p.2 p.1 < c} :=
    (measurable_fst hA).inter ((measurable_snd hB).inter
      (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const))
  have h := Measure.prod_apply (μ := volume) (ν := volume) hm
  rw [Measure.prod_apply_symm hm] at h
  have h1 : ∀ x, volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ∈ A ∧ p.2 ∈ B ∧ dist p.2 p.1 < c}) =
      A.indicator (fun x ↦ volume (B ∩ ball x c)) x := by
    intro x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      congr 1
      ext y
      simp [hx]
    · simp [hx]
  have h2 : ∀ y, volume ((fun x ↦ (x, y)) ⁻¹'
        {p : ℝ × ℝ | p.1 ∈ A ∧ p.2 ∈ B ∧ dist p.2 p.1 < c}) =
      B.indicator (fun y ↦ volume (A ∩ ball y c)) y := by
    intro y
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
      congr 1
      ext x
      simp [hy, dist_comm]
    · simp [hy]
  simp only [h1, h2] at h
  rw [lintegral_indicator hA, lintegral_indicator hB] at h
  exact h.symm

/-- Moving the centre of an interval changes the measure of `A ∩ ball y c` by at most the
displacement. -/
private theorem lipschitzWith_volumeReal_inter_ball (A : Set ℝ) (c : ℝ) :
    LipschitzWith 1 fun y : ℝ ↦ volume.real (A ∩ ball y c) := by
  refine LipschitzWith.of_le_add fun y z ↦ ?_
  have hfin : ∀ w : ℝ, volume (A ∩ ball w c) ≠ ∞ := fun w ↦
    measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne
  have hdiff : volume (ball y c \ ball z c) ≤ ENNReal.ofReal (dist y z) := by
    rw [Real.ball_eq_Ioo, Real.ball_eq_Ioo, Real.dist_eq]
    rcases le_total y z with h | h
    · refine (measure_mono (t := Ioc (y - c) (z - c)) fun w hw ↦ ?_).trans ?_
      · obtain ⟨⟨h1, h2⟩, h3⟩ := hw
        refine ⟨h1, le_of_not_gt fun h4 ↦ h3 ⟨h4, by linarith⟩⟩
      · rw [Real.volume_Ioc, abs_sub_comm]
        exact ENNReal.ofReal_le_ofReal (le_of_eq_of_le (by ring) (le_abs_self _))
    · refine (measure_mono (t := Ico (z + c) (y + c)) fun w hw ↦ ?_).trans ?_
      · obtain ⟨⟨h1, h2⟩, h3⟩ := hw
        refine ⟨le_of_not_gt fun h4 ↦ h3 ⟨by linarith, h4⟩, h2⟩
      · rw [Real.volume_Ico]
        exact ENNReal.ofReal_le_ofReal (le_of_eq_of_le (by ring) (le_abs_self _))
  have hle : volume (A ∩ ball y c) ≤ volume (A ∩ ball z c) + ENNReal.ofReal (dist y z) := by
    refine le_trans ?_ (add_le_add le_rfl hdiff)
    refine (measure_mono fun w hw ↦ ?_).trans (measure_union_le _ _)
    by_cases h : w ∈ ball z c
    · exact Or.inl ⟨hw.1, h⟩
    · exact Or.inr ⟨hw.2, h⟩
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin z, ENNReal.ofReal_ne_top⟩) hle
  rwa [ENNReal.toReal_add (hfin z) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal dist_nonneg]
    at this

/-- A `1`-Lipschitz function that goes from a value `≤ t` to a value `> t'` on the left of `p`
spends a length at least `t' - t` between the levels `t` and `t'` there. -/
private theorem ofReal_sub_le_volume_between {f : ℝ → ℝ} (hf : LipschitzWith 1 f) {p q t t' : ℝ}
    (hp : t' < f p) (hqp : q ≤ p) (hq : f q ≤ t) :
    ENNReal.ofReal (t' - t) ≤ volume ({y | t < f y ∧ f y ≤ t'} ∩ Iio p) := by
  have hc := hf.continuous
  set S := {y | y ≤ p ∧ f y ≤ t}
  have hSc : IsClosed S := isClosed_Iic.inter (isClosed_le hc continuous_const)
  have hSb : BddAbove S := ⟨p, fun y hy ↦ hy.1⟩
  have h0 : sSup S ∈ S := hSc.csSup_mem ⟨q, hqp, hq⟩ hSb
  set y0 := sSup S
  set U := {y | y0 ≤ y ∧ t' ≤ f y}
  have hUc : IsClosed U := isClosed_Ici.inter (isClosed_le continuous_const hc)
  have hUb : BddBelow U := ⟨y0, fun y hy ↦ hy.1⟩
  have h1 : sInf U ∈ U := hUc.csInf_mem ⟨p, h0.1, hp.le⟩ hUb
  have h1p : sInf U ≤ p := csInf_le hUb ⟨h0.1, hp.le⟩
  set y1 := sInf U
  have hlen : t' - t ≤ y1 - y0 := by
    have h := hf.dist_le_mul y1 y0
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h1.1)]
      at h
    have := le_abs_self (f y1 - f y0)
    linarith [h0.2, h1.2]
  refine (ENNReal.ofReal_le_ofReal hlen).trans ?_
  rw [← Real.volume_Ioo]
  refine measure_mono fun y hy ↦ ?_
  have hyp : y < p := hy.2.trans_le h1p
  refine ⟨⟨?_, ?_⟩, hyp⟩
  · by_contra h
    exact absurd (le_csSup hSb ⟨hyp.le, not_lt.1 h⟩) (not_le.2 hy.1)
  · by_contra h
    exact absurd (csInf_le hUb ⟨hy.1.le, (not_le.1 h).le⟩) (not_le.2 hy.2)

/-- The measures of the superlevel sets of a `1`-Lipschitz function, with a superlevel set of finite
measure, decrease at least at the speed `2`. -/
private theorem volume_superlevel_add_le {f : ℝ → ℝ} (hf : LipschitzWith 1 f) {p t t' : ℝ}
    (htt : t < t') (hp : t' < f p) (hfin : volume {y | t < f y} ≠ ∞) :
    volume {y | t' < f y} + ENNReal.ofReal (2 * (t' - t)) ≤ volume {y | t < f y} := by
  have hc := hf.continuous
  have hleft : ∃ q ≤ p, f q ≤ t := by
    by_contra! h
    refine hfin (top_unique ?_)
    rw [← Real.volume_Iic (a := p)]
    exact measure_mono fun y hy ↦ h y hy
  have hright : ∃ q ≥ p, f q ≤ t := by
    by_contra! h
    refine hfin (top_unique ?_)
    rw [← Real.volume_Ici (a := p)]
    exact measure_mono fun y hy ↦ h y hy
  set M := {y | t < f y ∧ f y ≤ t'} with hM
  have hMm : MeasurableSet M :=
    (measurableSet_lt measurable_const hc.measurable).inter
      (measurableSet_le hc.measurable measurable_const)
  have h1 : ENNReal.ofReal (t' - t) ≤ volume (M ∩ Iio p) := by
    obtain ⟨q, hqp, hq⟩ := hleft
    exact ofReal_sub_le_volume_between hf hp hqp hq
  have h2 : ENNReal.ofReal (t' - t) ≤ volume (M \ Iio p) := by
    obtain ⟨q, hqp, hq⟩ := hright
    have hr : Isometry fun y : ℝ ↦ 2 * p - y :=
      Isometry.of_dist_eq fun a b ↦ by
        rw [Real.dist_eq, Real.dist_eq, abs_sub_comm a b]
        ring_nf
    have hg : LipschitzWith 1 (f ∘ fun y ↦ 2 * p - y) := by
      simpa using hf.comp hr.lipschitzWith
    have h := ofReal_sub_le_volume_between hg (p := p) (q := 2 * p - q)
      (t := t) (t' := t') (by simpa [two_mul] using hp) (by linarith) (by simpa using hq)
    have hpre : {y | t < (f ∘ fun y ↦ 2 * p - y) y ∧ (f ∘ fun y ↦ 2 * p - y) y ≤ t'} ∩ Iio p =
        (fun y ↦ 2 * p - y) ⁻¹' (M ∩ Ioi p) := by
      ext y
      simp only [hM, Function.comp_apply, mem_inter_iff, mem_ofPred_eq, mem_Iio, mem_preimage,
        mem_Ioi]
      exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hpre, (volume.measurePreserving_sub_left (2 * p)).measure_preimage
      (hMm.inter measurableSet_Ioi).nullMeasurableSet] at h
    exact h.trans (measure_mono fun y hy ↦ ⟨hy.1, not_lt.2 (le_of_lt hy.2)⟩)
  have h3 : ENNReal.ofReal (2 * (t' - t)) ≤ volume M := by
    rw [two_mul, ENNReal.ofReal_add (sub_pos.2 htt).le (sub_pos.2 htt).le,
      ← measure_inter_add_sdiff M (measurableSet_Iio (a := p))]
    exact add_le_add h1 h2
  refine (add_le_add le_rfl h3).trans (le_of_eq ?_)
  rw [← measure_union _ hMm]
  · congr 1
    ext y
    simp only [hM, mem_union, mem_ofPred_eq]
    constructor
    · rintro (h | h)
      · exact htt.trans h
      · exact h.1
    · intro h
      exact (lt_or_ge t' (f y)).imp_right fun h' ↦ ⟨h, h'⟩
  · exact Set.disjoint_left.2 fun y hy hy' ↦ (not_lt.2 hy'.2) hy

/-- **The comparison of the levels.** If `m` and `m'` have the same finite integral on `(0, ∞)`,
`m'` is nonincreasing, and the set where `m' < m` is an initial interval (in the sense of `hcross`)
which is bounded, then `∫ min β m ≤ ∫ min β m'`. -/
private theorem setLIntegral_min_le {m m' : ℝ → ℝ≥0∞} (hm : Antitone m) (hm' : Antitone m')
    (hint : ∫⁻ t in Ioi 0, m t = ∫⁻ t in Ioi 0, m' t) (hfin : ∫⁻ t in Ioi 0, m t ≠ ∞)
    (hbdd : BddAbove {t | 0 < t ∧ m' t < m t})
    (hcross : ∀ t t', 0 < t → t < t' → m' t' < m t' → m' t ≤ m t) (β : ℝ≥0∞) :
    ∫⁻ t in Ioi 0, min β (m t) ≤ ∫⁻ t in Ioi 0, min β (m' t) := by
  set E := insert 0 {t | 0 < t ∧ m' t < m t}
  have hEb : BddAbove E := hbdd.insert 0
  set t0 := sSup E
  have hbefore : ∀ t, 0 < t → t < t0 → m' t ≤ m t := by
    intro t ht htt
    obtain ⟨t', ht', htt'⟩ := exists_lt_of_lt_csSup (insert_nonempty _ _) htt
    rcases ht' with rfl | ht'
    · exact absurd htt' (not_lt.2 ht.le)
    · exact hcross t t' ht htt' ht'.2
  have hafter : ∀ t, 0 < t → t0 < t → m t ≤ m' t := fun t ht htt ↦
    le_of_not_gt fun h ↦ not_le.2 htt (le_csSup hEb (mem_insert_of_mem _ ⟨ht, h⟩))
  have hae : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 < t ∧ t ≠ t0 :=
    (ae_restrict_mem measurableSet_Ioi).and
      (ae_restrict_of_ae (Measure.ae_ne volume t0))
  by_cases hβ : β ≤ m' t0
  · refine lintegral_mono_ae (hae.mono fun t ht ↦ ?_)
    rcases lt_or_gt_of_ne ht.2 with h | h
    · rw [min_eq_left (hβ.trans (hm' h.le))]
      exact min_le_left _ _
    · exact min_le_min le_rfl (hafter t ht.1 h)
  · have hsub : ∫⁻ t in Ioi 0, (m' t - β) ≤ ∫⁻ t in Ioi 0, (m t - β) := by
      refine lintegral_mono_ae (hae.mono fun t ht ↦ ?_)
      rcases lt_or_gt_of_ne ht.2 with h | h
      · exact tsub_le_tsub_right (hbefore t ht.1 h) _
      · rw [tsub_eq_zero_of_le ((hm' h.le).trans (not_le.1 hβ).le)]
        exact zero_le
    have hsplit : ∀ k : ℝ → ℝ≥0∞, Antitone k →
        ∫⁻ t in Ioi 0, k t = (∫⁻ t in Ioi 0, min β (k t)) + ∫⁻ t in Ioi 0, (k t - β) := by
      intro k hk
      rw [← lintegral_add_left (measurable_const.min hk.measurable)]
      refine lintegral_congr fun t ↦ ?_
      rcases le_total β (k t) with h | h
      · rw [min_eq_left h, add_tsub_cancel_of_le h]
      · rw [min_eq_right h, tsub_eq_zero_of_le h, add_zero]
    have hfin' : ∫⁻ t in Ioi 0, (m t - β) ≠ ∞ :=
      ne_top_of_le_ne_top hfin (lintegral_mono fun t ↦ tsub_le_self)
    refine (ENNReal.add_le_add_iff_right hfin').1 ?_
    rw [← hsplit m hm, hint, hsplit m' hm']
    exact add_le_add le_rfl hsub

/-- The overlap of the centred interval of length `a` with `(y - c, y + c)` exceeds a level
`0 < t` exactly on a centred interval, if `t < min a (2c)`, and nowhere otherwise. -/
private theorem setOf_lt_volumeReal_ball_inter {a c t : ℝ} (ht : 0 < t) :
    {y : ℝ | t < volume.real (ball (0 : ℝ) (a / 2) ∩ ball y c)} =
      if t < min a (2 * c) then ball 0 (a / 2 + c - t) else ∅ := by
  have h : ∀ y : ℝ, t < volume.real (ball (0 : ℝ) (a / 2) ∩ ball y c) ↔
      t < min (a / 2) (y + c) - max (-(a / 2)) (y - c) := by
    intro y
    rw [Real.ball_eq_Ioo, Real.ball_eq_Ioo, Ioo_inter_Ioo, measureReal_def, Real.volume_Ioo,
      zero_sub, zero_add]
    rw [ENNReal.toReal_ofReal', lt_max_iff, or_iff_left (not_lt.2 ht.le)]
  ext y
  rw [mem_ofPred_eq, h]
  have key : t < min (a / 2) (y + c) - max (-(a / 2)) (y - c) ↔
      t < min a (2 * c) ∧ |y| < a / 2 + c - t := by
    rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', max_lt_iff, lt_sub_iff_add_lt,
      lt_sub_iff_add_lt, lt_min_iff, lt_min_iff, lt_min_iff, abs_lt]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  rw [key]
  split_ifs with hT
  · simp [hT]
  · simp [hT]

/-- `riesz_interval` for sets of finite measure and `c > 0`. -/
private theorem riesz_interval_of_ne_top {A B : Set ℝ} (hA : MeasurableSet A)
    {c : ℝ} (hc : 0 < c) (hAt : volume A ≠ ∞) (hBt : volume B ≠ ∞) :
    ∫⁻ y in B, volume (A ∩ ball y c) ≤
      ∫⁻ y in eball (0 : ℝ) (volume B / 2), volume (eball (0 : ℝ) (volume A / 2) ∩ ball y c) := by
  set a := volume.real A with ha
  set b := volume.real B with hb
  have heball : ∀ S : Set ℝ, volume S ≠ ∞ →
      eball (0 : ℝ) (volume S / 2) = ball 0 (volume.real S / 2) := by
    intro S hS
    rw [← Metric.eball_ofReal, ENNReal.ofReal_div_of_pos two_pos, measureReal_def,
      ENNReal.ofReal_toReal hS, ENNReal.ofReal_ofNat]
  rw [heball A hAt, heball B hBt, ← ha, ← hb]
  set A' := ball (0 : ℝ) (a / 2) with hA'
  set B' := ball (0 : ℝ) (b / 2)
  have hA'v : volume A' = volume A := by
    rw [hA', Real.volume_ball, mul_div_cancel₀ a two_ne_zero, ha, measureReal_def,
      ENNReal.ofReal_toReal hAt]
  have hfin : ∀ (S : Set ℝ) (y : ℝ), volume (S ∩ ball y c) ≠ ∞ := fun S y ↦
    measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne
  set ψ := fun y ↦ volume.real (A ∩ ball y c)
  set ψ' := fun y ↦ volume.real (A' ∩ ball y c)
  have hψL : LipschitzWith 1 ψ := lipschitzWith_volumeReal_inter_ball A c
  have hψL' : LipschitzWith 1 ψ' := lipschitzWith_volumeReal_inter_ball A' c
  have hψv : ∀ y, volume (A ∩ ball y c) = ENNReal.ofReal (ψ y) := fun y ↦
    (ENNReal.ofReal_toReal (hfin A y)).symm
  have hψv' : ∀ y, volume (A' ∩ ball y c) = ENNReal.ofReal (ψ' y) := fun y ↦
    (ENNReal.ofReal_toReal (hfin A' y)).symm
  set m := fun t : ℝ ↦ volume {y | t < ψ y} with hm
  set m' := fun t : ℝ ↦ volume {y | t < ψ' y} with hm'
  have hanti : ∀ f : ℝ → ℝ, Antitone fun t : ℝ ↦ volume {y | t < f y} := fun f s t hst ↦
    measure_mono fun y (hy : t < f y) ↦ hst.trans_lt hy
  -- layer cake on a set
  have cake : ∀ (S : Set ℝ) (f : ℝ → ℝ), (∀ y, 0 ≤ f y) → Measurable f →
      ∫⁻ y in S, ENNReal.ofReal (f y) = ∫⁻ t in Ioi 0, volume ({y | t < f y} ∩ S) := by
    intro S f hf0 hfm
    rw [lintegral_eq_lintegral_meas_lt _ (.of_forall hf0) hfm.aemeasurable]
    exact lintegral_congr fun t ↦
      Measure.restrict_apply (measurableSet_lt measurable_const hfm)
  have hψ0 : ∀ y, 0 ≤ ψ y := fun y ↦ measureReal_nonneg
  have hψ0' : ∀ y, 0 ≤ ψ' y := fun y ↦ measureReal_nonneg
  -- the integrals of `m` and `m'`
  have htot : ∫⁻ t in Ioi 0, m t = volume A * ENNReal.ofReal (2 * c) := by
    rw [← lintegral_volume_inter_ball hA c]
    have h := cake univ ψ hψ0 hψL.continuous.measurable
    simp only [Measure.restrict_univ, inter_univ] at h
    simp only [hψv, h, hm]
  have htot' : ∫⁻ t in Ioi 0, m' t = volume A * ENNReal.ofReal (2 * c) := by
    rw [← hA'v, ← lintegral_volume_inter_ball measurableSet_ball c]
    have h := cake univ ψ' hψ0' hψL'.continuous.measurable
    simp only [Measure.restrict_univ, inter_univ] at h
    simp only [← hA', hψv', h, hm']
  have htotfin : ∫⁻ t in Ioi 0, m t ≠ ∞ :=
    htot ▸ ENNReal.mul_ne_top hAt ENNReal.ofReal_ne_top
  have hmfin : ∀ t, 0 < t → m t ≠ ∞ := by
    intro t ht h
    have h1 : ∫⁻ _ in Ioc 0 t, (∞ : ℝ≥0∞) ≤ ∫⁻ s in Ioi 0, m s := by
      refine (setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_).trans
        (lintegral_mono_set Ioc_subset_Ioi_self)
      exact h ▸ hanti ψ hs.2
    rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
      ENNReal.top_mul (ENNReal.ofReal_pos.2 ht).ne', top_le_iff] at h1
    exact htotfin h1
  -- the level sets of `ψ'`
  set T := min a (2 * c) with hT
  have hm'eq : ∀ t, 0 < t → m' t = if t < T then ENNReal.ofReal (a + 2 * c - 2 * t) else 0 := by
    intro t ht
    simp only [hm', ψ', hA', setOf_lt_volumeReal_ball_inter ht, ← hT]
    split_ifs
    · rw [Real.volume_ball]
      ring_nf
    · exact measure_empty
  have hψT : ∀ y, ψ y ≤ T := by
    intro y
    refine le_min (ENNReal.toReal_mono hAt (measure_mono inter_subset_left)) ?_
    refine (ENNReal.toReal_mono measure_ball_lt_top.ne
      (measure_mono (inter_subset_right (s := A) (t := ball y c)))).trans (le_of_eq ?_)
    rw [Real.volume_ball, ENNReal.toReal_ofReal (by positivity)]
  have hpoint : ∀ t, 0 < m t → ∃ p, t < ψ p := fun t ht ↦
    nonempty_of_measure_ne_zero ht.ne'
  have hbdd : BddAbove {t | 0 < t ∧ m' t < m t} := by
    refine ⟨T, fun t ht ↦ ?_⟩
    obtain ⟨p, hp⟩ := hpoint t (pos_of_gt ht.2)
    exact hp.le.trans (hψT p)
  have hcross : ∀ t t', 0 < t → t < t' → m' t' < m t' → m' t ≤ m t := by
    intro t t' ht htt h
    obtain ⟨p, hp⟩ := hpoint t' (pos_of_gt h)
    have ht'T : t' < T := hp.trans_le (hψT p)
    have hstep := volume_superlevel_add_le hψL htt hp (hmfin t ht)
    rw [hm'eq t' (ht.trans htt), ite_eq_left ht'T] at h
    rw [hm'eq t ht, ite_eq_left (htt.trans ht'T)]
    have h2 : 0 ≤ a + 2 * c - 2 * t' := by
      have h3 : T ≤ a := min_le_left _ _
      have h4 : T ≤ 2 * c := min_le_right _ _
      linarith
    calc ENNReal.ofReal (a + 2 * c - 2 * t)
        = ENNReal.ofReal (a + 2 * c - 2 * t') + ENNReal.ofReal (2 * (t' - t)) := by
          rw [← ENNReal.ofReal_add h2 (by linarith)]
          ring_nf
      _ ≤ m t' + ENNReal.ofReal (2 * (t' - t)) := add_le_add h.le le_rfl
      _ ≤ m t := hstep
  have hmain := setLIntegral_min_le (hanti ψ) (hanti ψ') (htot.trans htot'.symm) htotfin hbdd
    hcross (volume B)
  have hL : ∫⁻ y in B, volume (A ∩ ball y c) ≤ ∫⁻ t in Ioi 0, min (volume B) (m t) := by
    simp only [hψv]
    rw [cake B ψ hψ0 hψL.continuous.measurable]
    exact lintegral_mono fun t ↦
      le_min (measure_mono inter_subset_right) (measure_mono inter_subset_left)
  have hR : ∫⁻ y in B', volume (A' ∩ ball y c) = ∫⁻ t in Ioi 0, min (volume B) (m' t) := by
    simp only [hψv']
    rw [cake B' ψ' hψ0' hψL'.continuous.measurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hB'v : volume B' = volume B := by
      rw [Real.volume_ball, mul_div_cancel₀ b two_ne_zero, hb, measureReal_def,
        ENNReal.ofReal_toReal hBt]
    have hball : ∃ ρ, {y | t < ψ' y} = ball (0 : ℝ) ρ := by
      simp only [ψ', hA', setOf_lt_volumeReal_ball_inter ht]
      split_ifs
      · exact ⟨_, rfl⟩
      · exact ⟨0, ball_zero.symm⟩
    obtain ⟨ρ, hρ⟩ := hball
    simp only [hm', hρ, ← hB'v]
    rcases le_total ρ (b / 2) with h | h
    · have hs : ball (0 : ℝ) ρ ⊆ B' := ball_subset_ball h
      rw [inter_eq_left.2 hs, min_eq_right (measure_mono hs)]
    · have hs : B' ⊆ ball (0 : ℝ) ρ := ball_subset_ball h
      rw [inter_eq_right.2 hs, min_eq_left (measure_mono hs)]
  exact hL.trans (hmain.trans hR.ge)

/-- **Riesz's inequality in dimension one**, for the indicator of an interval. -/
theorem riesz_interval {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) (c : ℝ) :
    ∫⁻ x in A, volume (B ∩ ball x c) ≤
      ∫⁻ x in eball (0 : ℝ) (volume A / 2), volume (eball (0 : ℝ) (volume B / 2) ∩ ball x c) := by
  rcases le_or_gt c 0 with hc | hc
  · simp [ball_eq_empty.2 hc]
  have hv : ∀ S : Set ℝ, volume (eball (0 : ℝ) (volume S / 2)) = volume S := fun S ↦ by
    rw [Real.volume_eball, ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have htop : eball (0 : ℝ) (∞ / 2) = univ := by
    rw [ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top, Metric.eball_top]
  by_cases hAt : volume A = ∞
  · rw [hAt, htop, Measure.restrict_univ,
      lintegral_volume_inter_ball Metric.isOpen_eball.measurableSet, hv,
      ← lintegral_volume_inter_ball hB c]
    exact setLIntegral_le_lintegral _ _
  by_cases hBt : volume B = ∞
  · have h : ∀ x : ℝ, volume (ball x c) = ENNReal.ofReal (2 * c) := fun x ↦ Real.volume_ball x c
    rw [hBt, htop]
    simp only [univ_inter, h, setLIntegral_const, hv]
    refine (setLIntegral_mono' hA fun x _ ↦ ?_).trans_eq (setLIntegral_const _ _)
    exact (measure_mono inter_subset_right).trans_eq (h x)
  rw [setLIntegral_volume_inter_ball_comm hA hB,
    setLIntegral_volume_inter_ball_comm Metric.isOpen_eball.measurableSet
      Metric.isOpen_eball.measurableSet]
  exact riesz_interval_of_ne_top hA hc hAt hBt

end PeriodicRiesz
