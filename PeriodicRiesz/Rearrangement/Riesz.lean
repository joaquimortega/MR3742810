/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Energy.RiemannSum
public import PeriodicRiesz.Rearrangement.OneDim
public import TauCeti.MeasureTheory.Function.SchwarzRearrangement
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
public import TauCeti.MeasureTheory.Measure.Lebesgue.Steiner.Convergence

/-!
# Riesz's rearrangement inequality

Theorem 2 of the paper, and its consequence for the energy of a domain: among the sets of a given
measure the ball has the largest energy. The proof uses Steiner symmetrizations, whose convergence
to a ball is in Tau Ceti.

## Implementation notes

`riesz_interval` is applied on each pair of lines parallel to the direction of symmetrization
(`interaction_eq_lintegral_lines`).

SIMPLIFICATION (`riesz_ball`): no splicing of sequences of directions is needed. First `n`
symmetrizations bring `A` close to its ball; then `k` further ones, chosen for the symmetral of
`B`, bring `B` close to its ball, and `A` stays close.

SIMPLIFICATION (`theorem2`): the three layer cakes are done one after the other, and the case
`d = 0` needs no separate argument (`radial_eq_univ_or_ae_eq_ball`).

NOTEBOOK (paper, Theorem 2): `f` and `g` must be measurable, and for the usual `f^*` their level
sets must have finite measure; `H` is a function on `[0, ∞)`, not on `ℝ^d`. After it, `S^{d-1}` is
the unit sphere, not the unit ball.
-/

public section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal Real symmDiff

namespace PeriodicRiesz

variable {d : ℕ}

/-- The rearrangement of the paper is the Schwarz rearrangement of Tau Ceti. -/
theorem rearrangement_eq_schwarzRearrangement (f : Euc d → ℝ≥0∞) :
    rearrangement f = TauCeti.schwarzRearrangement volume f := by
  funext x
  rw [TauCeti.schwarzRearrangement_eq_schwarzProfile, TauCeti.schwarzProfile_def]
  rfl

/-- The function `x ↦ |B ∩ B(x, r)|` is measurable. -/
private theorem measurable_volume_inter_ball_euc {B : Set (Euc d)} (hB : MeasurableSet B)
    (r : ℝ) : Measurable fun x : Euc d ↦ volume (B ∩ ball x r) := by
  have hm : MeasurableSet {p : Euc d × Euc d | p.2 ∈ B ∧ dist p.2 p.1 < r} :=
    (measurable_snd hB).inter
      (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)
  exact measurable_measure_prodMk_left (ν := volume) hm

/-- The interaction of `A` and `B` in the orthogonal coordinates along the unit vector `e`: an
integral over the pairs of parallel lines of the interactions on the line. -/
private theorem interaction_eq_lintegral_lines {A B : Set (Euc d)} (hA : MeasurableSet A)
    (hB : MeasurableSet B) {r : ℝ} (hr : 0 < r) (e : Euc d) (he : ‖e‖ = 1) :
    ∫⁻ x in A, volume (B ∩ ball x r) =
      ∫⁻ x' : (ℝ ∙ e)ᗮ, ∫⁻ y' : (ℝ ∙ e)ᗮ, ∫⁻ σ in {σ : ℝ | (x' : Euc d) + σ • e ∈ A},
        volume ({τ : ℝ | (y' : Euc d) + τ • e ∈ B} ∩ ball σ (√(r ^ 2 - ‖x' - y'‖ ^ 2))) := by
  have hcont : Continuous fun p : (ℝ ∙ e)ᗮ × ℝ ↦ (p.1 : Euc d) + p.2 • e := by fun_prop
  -- the distance in coordinates
  have hdist : ∀ (x' y' : (ℝ ∙ e)ᗮ) (σ τ : ℝ),
      dist ((y' : Euc d) + τ • e) ((x' : Euc d) + σ • e) < r ↔
        dist τ σ < √(r ^ 2 - ‖x' - y'‖ ^ 2) := by
    intro x' y' σ τ
    have horth : inner ℝ ((y' : Euc d) - x') ((τ - σ) • e) = (0 : ℝ) := by
      rw [inner_smul_right, real_inner_comm,
        Submodule.mem_orthogonal_singleton_iff_inner_right.1
          (sub_mem y'.property x'.property), mul_zero]
    have hsq : dist ((y' : Euc d) + τ • e) ((x' : Euc d) + σ • e) ^ 2 =
        ‖x' - y'‖ ^ 2 + (τ - σ) ^ 2 := by
      have h : (y' : Euc d) + τ • e - ((x' : Euc d) + σ • e) =
          ((y' : Euc d) - x') + (τ - σ) • e := by module
      rw [dist_eq_norm, h, sq, norm_add_sq_eq_norm_sq_add_norm_sq_real horth, ← sq, ← sq,
        norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, norm_sub_rev,
        ← Submodule.coe_sub, Submodule.norm_coe]
    rw [Real.dist_eq, Real.lt_sqrt (abs_nonneg _), sq_abs,
      ← sq_lt_sq₀ dist_nonneg hr.le, hsq, lt_sub_iff_add_lt']
  -- the measure of `B ∩ B(x, r)`, for a point `x` in coordinates
  have hin : ∀ (x' : (ℝ ∙ e)ᗮ) (σ : ℝ), volume (B ∩ ball ((x' : Euc d) + σ • e) r) =
      ∫⁻ y' : (ℝ ∙ e)ᗮ,
        volume ({τ : ℝ | (y' : Euc d) + τ • e ∈ B} ∩ ball σ (√(r ^ 2 - ‖x' - y'‖ ^ 2))) := by
    intro x' σ
    have hm : MeasurableSet (B ∩ ball ((x' : Euc d) + σ • e) r) := hB.inter measurableSet_ball
    rw [← lintegral_indicator_one hm, TauCeti.lintegral_eq_lintegral_lintegral_line e he
      (measurable_one.indicator hm).aemeasurable]
    refine lintegral_congr fun y' ↦ ?_
    have hm' : MeasurableSet ({τ : ℝ | (y' : Euc d) + τ • e ∈ B} ∩
        ball σ (√(r ^ 2 - ‖x' - y'‖ ^ 2))) :=
      (hB.preimage (hcont.measurable.comp measurable_prodMk_left)).inter measurableSet_ball
    rw [← lintegral_indicator_one hm']
    refine lintegral_congr fun τ ↦ ?_
    have hiff : (y' : Euc d) + τ • e ∈ B ∩ ball ((x' : Euc d) + σ • e) r ↔
        τ ∈ {τ : ℝ | (y' : Euc d) + τ • e ∈ B} ∩ ball σ (√(r ^ 2 - ‖x' - y'‖ ^ 2)) :=
      and_congr_right fun _ ↦ hdist x' y' σ τ
    exact indicator_eq_indicator hiff rfl
  have hf : Measurable (A.indicator fun x ↦ volume (B ∩ ball x r)) :=
    (measurable_volume_inter_ball_euc hB r).indicator hA
  rw [← lintegral_indicator hA,
    TauCeti.lintegral_eq_lintegral_lintegral_line e he hf.aemeasurable]
  refine lintegral_congr fun x' ↦ ?_
  have hAs : MeasurableSet {σ : ℝ | (x' : Euc d) + σ • e ∈ A} :=
    hA.preimage (hcont.measurable.comp measurable_prodMk_left)
  -- measurability in `(σ, y')`
  have hjoint : Measurable fun p : ℝ × (ℝ ∙ e)ᗮ ↦
      volume ({τ : ℝ | (p.2 : Euc d) + τ • e ∈ B} ∩ ball p.1 (√(r ^ 2 - ‖x' - p.2‖ ^ 2))) := by
    have hm : MeasurableSet {q : (ℝ × (ℝ ∙ e)ᗮ) × ℝ | (q.1.2 : Euc d) + q.2 • e ∈ B ∧
        dist q.2 q.1.1 < √(r ^ 2 - ‖x' - q.1.2‖ ^ 2)} := by
      refine (hB.preimage (hcont.measurable.comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).inter
        (measurableSet_lt (measurable_snd.dist (measurable_fst.comp measurable_fst)) ?_)
      have h : Continuous fun q : (ℝ × (ℝ ∙ e)ᗮ) × ℝ ↦ √(r ^ 2 - ‖x' - q.1.2‖ ^ 2) := by
        fun_prop
      exact h.measurable
    exact measurable_measure_prodMk_left (ν := volume) hm
  rw [← lintegral_lintegral_swap (μ := volume.restrict {σ : ℝ | (x' : Euc d) + σ • e ∈ A})
      (f := fun σ (y' : (ℝ ∙ e)ᗮ) ↦ volume ({τ : ℝ | (y' : Euc d) + τ • e ∈ B} ∩
        ball σ (√(r ^ 2 - ‖x' - y'‖ ^ 2)))) (by exact hjoint.aemeasurable),
    ← lintegral_indicator hAs]
  refine lintegral_congr fun σ ↦ ?_
  by_cases h : (x' : Euc d) + σ • e ∈ A
  · rw [indicator_of_mem h, indicator_of_mem (show σ ∈ {σ : ℝ | (x' : Euc d) + σ • e ∈ A} from h),
      hin]
  · rw [indicator_of_notMem h,
      indicator_of_notMem (show σ ∉ {σ : ℝ | (x' : Euc d) + σ • e ∈ A} from h)]

/-- A Steiner symmetrization of both sets does not decrease the interaction of `A` and `B` for the
kernel `𝟙_{|x - y| < r}`. -/
theorem interaction_le_steinerSymmetrization {A B : Set (Euc d)} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (r : ℝ) (e : Euc d) (he : ‖e‖ = 1) :
    ∫⁻ x in A, volume (B ∩ ball x r) ≤
      ∫⁻ x in TauCeti.steinerSymmetrization e he A,
        volume (TauCeti.steinerSymmetrization e he B ∩ ball x r) := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  rw [interaction_eq_lintegral_lines hA hB hr e he,
    interaction_eq_lintegral_lines (TauCeti.measurableSet_steinerSymmetrization e he hA)
      (TauCeti.measurableSet_steinerSymmetrization e he hB) hr e he]
  refine lintegral_mono fun x' ↦ lintegral_mono fun y' ↦ ?_
  have hcont : Continuous fun p : (ℝ ∙ e)ᗮ × ℝ ↦ (p.1 : Euc d) + p.2 • e := by fun_prop
  simp only [TauCeti.lineSection_steinerSymmetrization]
  exact riesz_interval (hA.preimage (hcont.measurable.comp measurable_prodMk_left))
    (hB.preimage (hcont.measurable.comp measurable_prodMk_left)) _

/-- Tonelli: the measure of `S ∩ B(x, r)`, integrated over `x`, is `|S| |B(0, r)|`. -/
private theorem lintegral_volume_inter_ball_euc {S : Set (Euc d)} (hS : MeasurableSet S) (r : ℝ) :
    ∫⁻ x, volume (S ∩ ball x r) = volume S * volume (ball (0 : Euc d) r) := by
  have hm : MeasurableSet {p : Euc d × Euc d | p.2 ∈ S ∧ dist p.2 p.1 < r} :=
    (measurable_snd hS).inter
      (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)
  have h := Measure.prod_apply (μ := volume) (ν := volume) hm
  rw [Measure.prod_apply_symm hm] at h
  have h1 : ∀ y, volume ((fun x ↦ (x, y)) ⁻¹' {p : Euc d × Euc d | p.2 ∈ S ∧ dist p.2 p.1 < r}) =
      S.indicator (fun _ ↦ volume (ball (0 : Euc d) r)) y := by
    intro y
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy, ← Measure.addHaar_ball_center volume y r]
      congr 1
      ext x
      simp [hy, dist_comm]
    · simp [hy]
  simp only [h1] at h
  rw [lintegral_indicator_const hS, mul_comm] at h
  exact h.symm

/-- Balls of the same volume with the same centre `0` are equal. -/
private theorem ball_eq_ball_of_volume_eq {r s : ℝ}
    (h : volume (ball (0 : Euc d) r) = volume (ball (0 : Euc d) s)) :
    ball (0 : Euc d) r = ball 0 s := by
  wlog hrs : r ≤ s generalizing r s
  · exact (this h.symm (le_of_not_ge hrs)).symm
  rcases le_or_gt s 0 with hs | hs
  · rw [ball_eq_empty.2 hs, ball_eq_empty.2 (hrs.trans hs)]
  rcases hrs.eq_or_lt with rfl | hlt
  · rfl
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rcases le_or_gt r 0 with hr | hr
    · rw [ball_eq_empty.2 hr, measure_empty] at h
      exact absurd h (measure_ball_pos volume _ hs).ne
    · ext x
      rw [Subsingleton.elim x 0]
      simp [hr, hs]
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine absurd h (ne_of_lt ?_)
  rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
  refine ENNReal.mul_lt_mul_left ?_ ENNReal.ofReal_ne_top
    (ENNReal.pow_lt_pow_left Fintype.card_ne_zero ((ENNReal.ofReal_lt_ofReal_iff hs).2 hlt))
  exact (ENNReal.ofReal_pos.2 (div_pos (by positivity)
    (Real.Gamma_pos_of_pos (by positivity)))).ne'

/-- The interaction does not decrease along successive Steiner symmetrizations. -/
private theorem interaction_le_iterate {A B : Set (Euc d)} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (r : ℝ) (e : ℕ → Euc d) (he : ∀ k, ‖e k‖ = 1) (n : ℕ) :
    ∫⁻ x in A, volume (B ∩ ball x r) ≤
      ∫⁻ x in TauCeti.iterateSteinerSymmetrization e he A n,
        volume (TauCeti.iterateSteinerSymmetrization e he B n ∩ ball x r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [TauCeti.iterateSteinerSymmetrization_succ]
    exact ih.trans (interaction_le_steinerSymmetrization
      (TauCeti.measurableSet_iterateSteinerSymmetrization e he hA n)
      (TauCeti.measurableSet_iterateSteinerSymmetrization e he hB n) r _ _)

/-- The interaction is Lipschitz in the two sets for the measure of the differences. -/
private theorem interaction_le_add {A B A' B' : Set (Euc d)} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hA' : MeasurableSet A') (hB' : MeasurableSet B') (r : ℝ) :
    ∫⁻ x in A, volume (B ∩ ball x r) ≤ (∫⁻ x in A', volume (B' ∩ ball x r)) +
      (volume (A ∆ A') + volume (B ∆ B')) * volume (ball (0 : Euc d) r) := by
  have h1 : ∫⁻ x in A, volume (B ∩ ball x r) ≤ (∫⁻ x in A', volume (B ∩ ball x r)) +
      volume (A ∆ A') * volume (ball (0 : Euc d) r) := by
    have hsub : A ⊆ A' ∪ A \ A' := by
      rw [union_sdiff_self]
      exact subset_union_right
    refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans
      (add_le_add le_rfl ?_))
    refine (setLIntegral_mono' (hA.diff hA') (g := fun _ ↦ volume (ball (0 : Euc d) r))
      fun x _ ↦ ?_).trans ?_
    · exact (measure_mono inter_subset_right).trans_eq (Measure.addHaar_ball_center volume x r)
    · rw [setLIntegral_const, mul_comm]
      exact mul_le_mul_left (measure_mono subset_union_left) _
  have h2 : ∫⁻ x in A', volume (B ∩ ball x r) ≤ (∫⁻ x in A', volume (B' ∩ ball x r)) +
      volume (B ∆ B') * volume (ball (0 : Euc d) r) := by
    have hpt : ∀ x : Euc d, volume (B ∩ ball x r) ≤
        volume (B' ∩ ball x r) + volume ((B \ B') ∩ ball x r) := by
      intro x
      refine (measure_mono fun y hy ↦ ?_).trans (measure_union_le _ _)
      by_cases h : y ∈ B'
      · exact Or.inl ⟨h, hy.2⟩
      · exact Or.inr ⟨⟨hy.1, h⟩, hy.2⟩
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left (measurable_volume_inter_ball_euc hB' r)]
    refine add_le_add le_rfl ((setLIntegral_le_lintegral _ _).trans ?_)
    rw [lintegral_volume_inter_ball_euc (hB.diff hB')]
    exact mul_le_mul_left (measure_mono subset_union_left) _
  refine h1.trans ((add_le_add h2 le_rfl).trans_eq ?_)
  rw [add_mul, add_assoc, add_comm (volume (B ∆ B') * _)]

/-- Riesz's inequality for the indicators of two sets of finite measure and of a ball. -/
theorem riesz_ball {A B : Set (Euc d)} (hA : MeasurableSet A) (hB : MeasurableSet B) {rA rB : ℝ}
    (hrA : volume (ball (0 : Euc d) rA) = volume A) (hrB : volume (ball (0 : Euc d) rB) = volume B)
    (r : ℝ) :
    ∫⁻ x in A, volume (B ∩ ball x r) ≤
      ∫⁻ x in ball (0 : Euc d) rA, volume (ball (0 : Euc d) rB ∩ ball x r) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have key : ∀ (S : Set (Euc 0)) (ρ : ℝ), volume (ball (0 : Euc 0) ρ) = volume S →
        S = ball 0 ρ := by
      intro S ρ h
      rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · rw [measure_empty] at h
        rcases le_or_gt ρ 0 with hρ | hρ
        · exact (ball_eq_empty.2 hρ).symm
        · exact absurd h (measure_ball_pos volume _ hρ).ne'
      · have hS : S = univ := eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hx
        have hne : (ball (0 : Euc 0) ρ).Nonempty := by
          refine nonempty_of_measure_ne_zero (μ := volume) ?_
          rw [h, hS]
          exact (isOpen_univ.measure_pos volume univ_nonempty).ne'
        obtain ⟨z, hz⟩ := hne
        rw [hS]
        exact (eq_univ_of_forall fun y ↦ Subsingleton.elim z y ▸ hz).symm
    rw [← key A rA hrA, ← key B rB hrB]
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hAn : NullMeasurableSet A volume := hA.nullMeasurableSet
  have hBn : NullMeasurableSet B volume := hB.nullMeasurableSet
  have hV : volume (ball (0 : Euc d) r) ≠ ∞ := measure_ball_lt_top.ne
  obtain ⟨ρ, hρ, e, he, hlim⟩ :=
    hAn.exists_tendsto_volume_iterateSteinerSymmetrization_symmDiff_ball
      (hrA ▸ measure_ball_lt_top.ne)
  rw [ball_eq_ball_of_volume_eq (hρ.trans hrA.symm)] at hlim
  -- for every `ε`, symmetrals of `A` and `B` that are both close to the balls
  have key : ∀ ε : ℝ≥0∞, 0 < ε → ∫⁻ x in A, volume (B ∩ ball x r) ≤
      (∫⁻ x in ball (0 : Euc d) rA, volume (ball (0 : Euc d) rB ∩ ball x r)) +
        (ε + ε) * volume (ball (0 : Euc d) r) := by
    intro ε hε
    obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hε).exists
    set C := TauCeti.iterateSteinerSymmetrization e he A n
    set D := TauCeti.iterateSteinerSymmetrization e he B n
    have hCm : MeasurableSet C := TauCeti.measurableSet_iterateSteinerSymmetrization e he hA n
    have hDm : MeasurableSet D := TauCeti.measurableSet_iterateSteinerSymmetrization e he hB n
    have hDv : volume D = volume B := TauCeti.volume_iterateSteinerSymmetrization e he hBn n
    obtain ⟨σ, hσ, e', he', hlim'⟩ :=
      hDm.nullMeasurableSet.exists_tendsto_volume_iterateSteinerSymmetrization_symmDiff_ball
        (hDv ▸ hrB ▸ measure_ball_lt_top.ne)
    rw [ball_eq_ball_of_volume_eq (hσ.trans (hDv.trans hrB.symm))] at hlim'
    obtain ⟨k, hk⟩ := (hlim'.eventually_lt_const hε).exists
    have hCk : volume (TauCeti.iterateSteinerSymmetrization e' he' C k ∆ ball (0 : Euc d) rA) <
        ε :=
      (TauCeti.antitone_volume_iterateSteinerSymmetrization_symmDiff_ball e' he'
        hCm.nullMeasurableSet rA (Nat.zero_le k)).trans_lt (by simpa using hn)
    refine (interaction_le_iterate hA hB r e he n).trans
      ((interaction_le_iterate hCm hDm r e' he' k).trans ?_)
    refine (interaction_le_add (A' := ball (0 : Euc d) rA) (B' := ball (0 : Euc d) rB)
      (TauCeti.measurableSet_iterateSteinerSymmetrization e' he' hCm k)
      (TauCeti.measurableSet_iterateSteinerSymmetrization e' he' hDm k)
      measurableSet_ball measurableSet_ball r).trans ?_
    exact add_le_add le_rfl (mul_le_mul_left (add_le_add hCk.le hk.le) _)
  have hlim0 : Tendsto (fun ε : ℝ≥0∞ ↦
      (∫⁻ x in ball (0 : Euc d) rA, volume (ball (0 : Euc d) rB ∩ ball x r)) +
        (ε + ε) * volume (ball (0 : Euc d) r)) (𝓝[>] 0)
      (𝓝 ((∫⁻ x in ball (0 : Euc d) rA, volume (ball (0 : Euc d) rB ∩ ball x r)) +
        (0 + 0) * volume (ball (0 : Euc d) r))) :=
    tendsto_const_nhds.add (ENNReal.Tendsto.mul_const
      ((tendsto_id.add tendsto_id).mono_left nhdsWithin_le_nhds) (Or.inr hV))
  rw [add_zero, zero_mul, add_zero] at hlim0
  exact ge_of_tendsto hlim0 (eventually_nhdsWithin_of_forall key)

/-- The layer cake formula for a value in `ℝ≥0∞`. -/
private theorem lintegral_Ioi_indicator_lt (a : ℝ≥0∞) :
    ∫⁻ s in Ioi (0 : ℝ), {s : ℝ | ENNReal.ofReal s < a}.indicator 1 s = a := by
  have hm : MeasurableSet {s : ℝ | ENNReal.ofReal s < a} :=
    measurableSet_lt ENNReal.measurable_ofReal measurable_const
  rw [lintegral_indicator_one hm, Measure.restrict_apply hm]
  rcases eq_or_ne a ∞ with rfl | ha
  · simp [ENNReal.ofReal_lt_top]
  have h : {s : ℝ | ENNReal.ofReal s < a} ∩ Ioi 0 = Ioo 0 a.toReal := by
    ext s
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
    rw [and_comm]
    exact and_congr_right fun hs ↦ ENNReal.ofReal_lt_iff_lt_toReal hs.le ha
  rw [h, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal ha]

/-- The layer cake formula for the integral of a product. -/
private theorem lintegral_mul_eq_lintegral_superlevel {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SFinite μ] {φ w : α → ℝ≥0∞} (hφ : Measurable φ) (hw : Measurable w) :
    ∫⁻ x, φ x * w x ∂μ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x in {x | ENNReal.ofReal s < φ x}, w x ∂μ := by
  have hm : MeasurableSet {p : α × ℝ | ENNReal.ofReal p.2 < φ p.1} :=
    measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hφ.comp measurable_fst)
  have hF : Measurable fun p : α × ℝ ↦
      {p : α × ℝ | ENNReal.ofReal p.2 < φ p.1}.indicator (fun p ↦ w p.1) p :=
    (hw.comp measurable_fst).indicator hm
  calc ∫⁻ x, φ x * w x ∂μ
      = ∫⁻ x, (∫⁻ s in Ioi (0 : ℝ),
          {p : α × ℝ | ENNReal.ofReal p.2 < φ p.1}.indicator (fun p ↦ w p.1) (x, s)) ∂μ := by
        refine lintegral_congr fun x ↦ ?_
        conv_lhs => rw [← lintegral_Ioi_indicator_lt (φ x)]
        rw [← lintegral_mul_const _ (measurable_one.indicator
          (measurableSet_lt ENNReal.measurable_ofReal measurable_const))]
        refine lintegral_congr fun s ↦ ?_
        by_cases h : ENNReal.ofReal s < φ x <;> simp [h]
    _ = ∫⁻ s in Ioi (0 : ℝ), (∫⁻ x,
          {p : α × ℝ | ENNReal.ofReal p.2 < φ p.1}.indicator (fun p ↦ w p.1) (x, s) ∂μ) :=
        lintegral_lintegral_swap hF.aemeasurable
    _ = _ := by
        refine lintegral_congr fun s ↦ ?_
        rw [← lintegral_indicator (measurableSet_lt measurable_const hφ)]
        refine lintegral_congr fun x ↦ ?_
        by_cases h : ENNReal.ofReal s < φ x <;> simp [h]

/-- The triple layer cake: the integral `∫∫ f(x) g(y) h(x - y)` is an integral over the levels of
the same integrals for the indicators of the superlevel sets. -/
private theorem interaction_layerCake {f g h : Euc d → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) (hh : Measurable h) :
    ∫⁻ x, ∫⁻ y, f x * g y * h (x - y) =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
        ∫⁻ x in {x | ENNReal.ofReal s < f x},
          volume ({y | ENNReal.ofReal t < g y} ∩ {y | ENNReal.ofReal u < h (x - y)}) := by
  have hsub : Measurable fun p : Euc d × Euc d ↦ h (p.1 - p.2) :=
    hh.comp (measurable_fst.sub measurable_snd)
  -- the measure of the intersection of the two superlevel sets is measurable in `(x, u)`
  have hvol : ∀ t : ℝ, Measurable fun q : Euc d × ℝ ↦
      volume ({y | ENNReal.ofReal t < g y} ∩ {y | ENNReal.ofReal q.2 < h (q.1 - y)}) := by
    intro t
    have hm : MeasurableSet {p : (Euc d × ℝ) × Euc d |
        ENNReal.ofReal t < g p.2 ∧ ENNReal.ofReal p.1.2 < h (p.1.1 - p.2)} :=
      (measurableSet_lt measurable_const (hg.comp measurable_snd)).inter
        (measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_snd.comp measurable_fst))
          (hh.comp ((measurable_fst.comp measurable_fst).sub measurable_snd)))
    exact measurable_measure_prodMk_left (ν := volume) hm
  have hin : ∀ x, ∫⁻ y, g y * h (x - y) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
        volume ({y | ENNReal.ofReal t < g y} ∩ {y | ENNReal.ofReal u < h (x - y)}) := by
    intro x
    have hhx : Measurable fun y ↦ h (x - y) := hh.comp (measurable_const.sub measurable_id)
    rw [lintegral_mul_eq_lintegral_superlevel hg hhx]
    refine lintegral_congr fun t ↦ ?_
    have h1 := lintegral_mul_eq_lintegral_superlevel
      (μ := volume.restrict {y | ENNReal.ofReal t < g y}) hhx (measurable_const (a := 1))
    simp only [mul_one, setLIntegral_one] at h1
    rw [h1]
    refine lintegral_congr fun u ↦ ?_
    rw [Measure.restrict_apply (measurableSet_lt measurable_const hhx), inter_comm]
  have hJ : Measurable fun x ↦ ∫⁻ y, g y * h (x - y) :=
    Measurable.lintegral_prod_right' (ν := volume) (f := fun p ↦ g p.2 * h (p.1 - p.2))
      ((hg.comp measurable_snd).mul hsub)
  have h0 : ∫⁻ x, ∫⁻ y, f x * g y * h (x - y) = ∫⁻ x, f x * ∫⁻ y, g y * h (x - y) := by
    refine lintegral_congr fun x ↦ ?_
    have hhx : Measurable fun y ↦ h (x - y) := hh.comp (measurable_const.sub measurable_id)
    simp only [mul_assoc]
    exact lintegral_const_mul _ (hg.mul hhx)
  rw [h0, lintegral_mul_eq_lintegral_superlevel hf hJ]
  refine lintegral_congr fun s ↦ ?_
  simp only [hin]
  have h3 : Measurable fun q : Euc d × ℝ ↦ ∫⁻ u in Ioi (0 : ℝ),
      volume ({y | ENNReal.ofReal q.2 < g y} ∩ {y | ENNReal.ofReal u < h (q.1 - y)}) := by
    have hm : MeasurableSet {p : ((Euc d × ℝ) × ℝ) × Euc d |
        ENNReal.ofReal p.1.1.2 < g p.2 ∧ ENNReal.ofReal p.1.2 < h (p.1.1.1 - p.2)} :=
      (measurableSet_lt (ENNReal.measurable_ofReal.comp
          (measurable_snd.comp (measurable_fst.comp measurable_fst)))
        (hg.comp measurable_snd)).inter
        (measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_snd.comp measurable_fst))
          (hh.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).sub
            measurable_snd)))
    exact (measurable_measure_prodMk_left (ν := volume) hm).lintegral_prod_right'
      (ν := volume.restrict (Ioi (0 : ℝ)))
  rw [lintegral_lintegral_swap (by exact h3.aemeasurable)]
  refine lintegral_congr fun t ↦ ?_
  exact lintegral_lintegral_swap (by exact (hvol t).aemeasurable)

/-- A radially nonincreasing set is the whole space, or an open centred ball up to a null set. -/
private theorem radial_eq_univ_or_ae_eq_ball {C : Set (Euc d)}
    (hC : ∀ z ∈ C, ∀ w : Euc d, ‖w‖ ≤ ‖z‖ → w ∈ C) :
    C = univ ∨ ∃ R : ℝ, C =ᵐ[volume] ball (0 : Euc d) R := by
  refine or_iff_not_imp_left.2 fun hne ↦ ?_
  rcases C.eq_empty_or_nonempty with rfl | ⟨z0, hz0⟩
  · exact ⟨0, by rw [ball_zero]⟩
  obtain ⟨w, hw⟩ := (ne_univ_iff_exists_notMem C).1 hne
  have : Nontrivial (Euc d) := ⟨⟨w, z0, fun h ↦ hw (h ▸ hz0)⟩⟩
  have hbdd : BddAbove (norm '' C) :=
    ⟨‖w‖, forall_mem_image.2 fun z hz ↦ le_of_not_ge fun h ↦ hw (hC z hz w h)⟩
  set R := sSup (norm '' C)
  have h1 : ball (0 : Euc d) R ⊆ C := by
    intro x hx
    rw [mem_ball_zero_iff] at hx
    obtain ⟨_, ⟨z, hz, rfl⟩, hxz⟩ := exists_lt_of_lt_csSup (Set.Nonempty.image _ ⟨z0, hz0⟩) hx
    exact hC z hz x hxz.le
  have h2 : C ⊆ closedBall (0 : Euc d) R := fun x hx ↦
    mem_closedBall_zero_iff.2 (le_csSup hbdd (mem_image_of_mem _ hx))
  refine ⟨R, (ae_eq_of_subset_of_measure_ge h1 ?_ measurableSet_ball.nullMeasurableSet
    (ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono h2))).symm⟩
  exact (measure_mono h2).trans_eq (Measure.addHaar_closedBall_eq_addHaar_ball _ _ _)

/-- Every set of finite measure has the measure of a centred ball. -/
private theorem exists_volume_ball_eq_euc {S : Set (Euc d)} (hS : volume S ≠ ∞) :
    ∃ ρ : ℝ, volume (ball (0 : Euc d) ρ) = volume S := by
  rcases subsingleton_or_nontrivial (Euc d) with h | h
  · rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨0, by rw [ball_zero]⟩
    · refine ⟨1, congrArg volume ?_⟩
      rw [show S = univ from eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hx]
      exact eq_univ_of_forall fun y ↦ Subsingleton.elim (0 : Euc d) y ▸ mem_ball_self one_pos
  · obtain ⟨ρ, -, hρ⟩ := (volume : Measure (Euc d)).exists_nonneg_addHaar_ball_eq hS
    exact ⟨ρ, hρ⟩

/-- Riesz's inequality for two superlevel sets, possibly of infinite measure, and a ball. -/
private theorem riesz_superlevel {f g : Euc d → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (s t : ℝ≥0∞) (R : ℝ) :
    ∫⁻ x in {x | s < f x}, volume ({y | t < g y} ∩ ball x R) ≤
      ∫⁻ x in {x | s < rearrangement f x},
        volume ({y | t < rearrangement g y} ∩ ball x R) := by
  simp only [rearrangement_eq_schwarzRearrangement]
  -- a centred ball of no larger measure than a superlevel set is in its rearrangement
  have hsub : ∀ (f : Euc d → ℝ≥0∞) (s : ℝ≥0∞) (ρ : ℝ),
      volume (ball (0 : Euc d) ρ) ≤ volume {x | s < f x} →
        ball (0 : Euc d) ρ ⊆ {x | s < TauCeti.schwarzRearrangement volume f x} := by
    intro f s ρ h
    by_cases htop : volume {x | s < f x} = ∞
    · rw [TauCeti.setOf_lt_schwarzRearrangement_eq_univ volume f s htop]
      exact subset_univ _
    obtain ⟨r, -, hr, hrv⟩ := TauCeti.exists_setOf_lt_schwarzRearrangement_eq_ball volume f s htop
    rw [hr]
    rw [← hrv] at h
    rcases h.lt_or_eq with h | h
    · refine ball_subset_ball (le_of_not_ge fun hle ↦ ?_)
      exact not_le.2 h (measure_mono (ball_subset_ball hle))
    · exact (ball_eq_ball_of_volume_eq h).subset
  set S := {x | s < f x}
  set T := {y | t < g y}
  have hSm : MeasurableSet S := measurableSet_lt measurable_const hf
  have hTm : MeasurableSet T := measurableSet_lt measurable_const hg
  set Sk := fun k : ℕ ↦ S ∩ ball (0 : Euc d) k
  set Tk := fun k : ℕ ↦ T ∩ ball (0 : Euc d) k
  have hmono : ∀ U : Set (Euc d), Monotone fun k : ℕ ↦ U ∩ ball (0 : Euc d) k := fun U i j hij ↦
    inter_subset_inter_right _ (ball_subset_ball (Nat.cast_le.2 hij))
  have hunion : ∀ U : Set (Euc d), ⋃ k : ℕ, U ∩ ball (0 : Euc d) k = U := fun U ↦ by
    rw [← inter_iUnion, iUnion_ball_nat, inter_univ]
  have hk : ∀ k, ∫⁻ x in Sk k, volume (Tk k ∩ ball x R) ≤
      ∫⁻ x in {x | s < TauCeti.schwarzRearrangement volume f x},
        volume ({y | t < TauCeti.schwarzRearrangement volume g y} ∩ ball x R) := by
    intro k
    have hfin : ∀ U : Set (Euc d), volume (U ∩ ball (0 : Euc d) k) ≠ ∞ := fun U ↦
      measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne
    obtain ⟨ρ, hρ⟩ := exists_volume_ball_eq_euc (hfin S)
    obtain ⟨σ, hσ⟩ := exists_volume_ball_eq_euc (hfin T)
    refine (riesz_ball (hSm.inter measurableSet_ball) (hTm.inter measurableSet_ball)
      hρ hσ R).trans ?_
    refine (lintegral_mono fun x ↦ measure_mono (inter_subset_inter_left _ ?_)).trans
      (lintegral_mono_set ?_)
    · exact hsub g t σ (hσ.le.trans (measure_mono inter_subset_left))
    · exact hsub f s ρ (hρ.le.trans (measure_mono inter_subset_left))
  have hlim : ∫⁻ x in S, volume (T ∩ ball x R) =
      ⨆ k, ∫⁻ x in Sk k, volume (Tk k ∩ ball x R) := by
    have hT' : ∀ x : Euc d, volume (T ∩ ball x R) = ⨆ k, volume (Tk k ∩ ball x R) := by
      intro x
      have hm : Monotone fun k ↦ Tk k ∩ ball x R := fun i j hij ↦
        inter_subset_inter_left _ (hmono T hij)
      rw [← hm.measure_iUnion, ← iUnion_inter]
      simp only [Tk, hunion]
    have hmk : ∀ k, Measurable fun x ↦ (Sk k).indicator (fun x ↦ volume (Tk k ∩ ball x R)) x :=
      fun k ↦ (measurable_volume_inter_ball_euc (hTm.inter measurableSet_ball) R).indicator
        (hSm.inter measurableSet_ball)
    simp only [← lintegral_indicator (hSm.inter measurableSet_ball), ← lintegral_indicator hSm,
      Sk] at hmk ⊢
    rw [← lintegral_iSup hmk]
    · refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx, hT']
        obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
        refine le_antisymm (iSup_le fun k ↦ le_iSup_of_le (max k n) ?_) (iSup_mono fun k ↦ ?_)
        · rw [indicator_of_mem (show x ∈ S ∩ ball (0 : Euc d) (max k n : ℕ) from
            ⟨hx, mem_ball_zero_iff.2 (hn.trans_le (Nat.cast_le.2 (le_max_right _ _)))⟩)]
          exact measure_mono (inter_subset_inter_left _ (hmono T (le_max_left _ _)))
        · exact indicator_le_self _ _ _
      · simp [hx]
    · intro i j hij x
      refine (indicator_le_indicator_of_subset (hmono S hij) (fun _ ↦ zero_le) x).trans ?_
      exact indicator_le_indicator
        (measure_mono (inter_subset_inter_left _ (hmono T hij)))
  rw [hlim]
  exact iSup_le hk

/-- **Theorem 2** (Riesz's rearrangement inequality). For measurable `f, g ≥ 0` on `ℝ^d` and a
nonincreasing `H ≥ 0`, `∫∫ f(x) g(y) H(|x - y|) dx dy ≤ ∫∫ f^*(x) g^*(y) H(|x - y|) dx dy`, where
`f^*` and `g^*` are the symmetric decreasing rearrangements. -/
theorem theorem2 {f g : Euc d → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) {H : ℝ → ℝ≥0∞}
    (hH : AntitoneOn H (Ici 0)) :
    ∫⁻ x, ∫⁻ y, f x * g y * H ‖x - y‖ ≤
      ∫⁻ x, ∫⁻ y, rearrangement f x * rearrangement g y * H ‖x - y‖ := by
  set h : Euc d → ℝ≥0∞ := fun z ↦ H ‖z‖
  have hhm : Measurable h := by
    have hm : Antitone fun r : ℝ ↦ H (max r 0) := fun a b hab ↦
      hH (le_max_right a 0) (le_max_right b 0) (max_le_max hab le_rfl)
    have := hm.measurable.comp (measurable_norm (α := Euc d))
    simpa only [Function.comp_def, max_eq_left (norm_nonneg _)] using this
  have hfs : Measurable (rearrangement f) := by
    rw [rearrangement_eq_schwarzRearrangement]
    exact TauCeti.measurable_schwarzRearrangement volume f
  have hgs : Measurable (rearrangement g) := by
    rw [rearrangement_eq_schwarzRearrangement]
    exact TauCeti.measurable_schwarzRearrangement volume g
  change ∫⁻ x, ∫⁻ y, f x * g y * h (x - y) ≤
    ∫⁻ x, ∫⁻ y, rearrangement f x * rearrangement g y * h (x - y)
  rw [interaction_layerCake hf hg hhm, interaction_layerCake hfs hgs hhm]
  refine lintegral_mono fun s ↦ lintegral_mono fun t ↦ lintegral_mono fun u ↦ ?_
  set C : Set (Euc d) := {z | ENNReal.ofReal u < h z}
  have hCy : ∀ x : Euc d, {y | ENNReal.ofReal u < h (x - y)} = (fun y ↦ x - y) ⁻¹' C :=
    fun _ ↦ rfl
  have hrad : ∀ z ∈ C, ∀ w : Euc d, ‖w‖ ≤ ‖z‖ → w ∈ C := fun z hz w hw ↦
    lt_of_lt_of_le hz (hH (norm_nonneg w) (norm_nonneg z) hw)
  simp only [hCy]
  rcases radial_eq_univ_or_ae_eq_ball hrad with hu | ⟨R, hR⟩
  · simp only [hu, preimage_univ, inter_univ, setLIntegral_const]
    simp only [rearrangement_eq_schwarzRearrangement,
      TauCeti.addHaar_setOf_lt_schwarzRearrangement, le_refl]
  have hball : ∀ (U : Set (Euc d)) (x : Euc d),
      volume (U ∩ (fun y ↦ x - y) ⁻¹' C) = volume (U ∩ ball x R) := by
    intro U x
    have hpre : (fun y ↦ x - y) ⁻¹' ball (0 : Euc d) R = ball x R := by
      ext y
      rw [mem_preimage, mem_ball_zero_iff, mem_ball, dist_eq_norm, norm_sub_rev]
    refine measure_congr (Filter.EventuallyEqSet.inter Filter.EventuallyEqSet.rfl ?_)
    rw [← hpre]
    exact (volume.measurePreserving_sub_left x).quasiMeasurePreserving.preimage_ae_eq hR
  simp only [hball]
  exact riesz_superlevel hf hg _ _ R

/-- The rearrangement of the indicator of a set of finite measure is the indicator of the open
centred ball with the same measure. -/
theorem rearrangement_indicator_one {D : Set (Euc d)} {r : ℝ}
    (hr : volume (ball (0 : Euc d) r) = volume D) :
    rearrangement (D.indicator 1) = (ball (0 : Euc d) r).indicator (1 : Euc d → ℝ≥0∞) := by
  rw [rearrangement_eq_schwarzRearrangement]
  change TauCeti.schwarzRearrangement volume (D.indicator fun _ ↦ 1) = _
  rw [TauCeti.schwarzRearrangement_indicator, ← hr]
  congr 1
  ext x
  rw [mem_ball, dist_zero_right]
  constructor
  · intro hx
    by_contra hc
    exact absurd (measure_mono (ball_subset_ball (not_lt.1 hc))) (not_le.2 hx)
  · intro hx
    change volume (ball (0 : Euc d) ‖x‖) < volume (ball (0 : Euc d) r)
    have h0 : 0 < r := (norm_nonneg x).trans_lt hx
    rcases Nat.eq_zero_or_pos d with rfl | h
    · have : x = 0 := Subsingleton.elim _ _
      subst this
      simpa using measure_ball_pos volume (0 : Euc 0) h0
    · have : Nonempty (Fin d) := ⟨⟨0, h⟩⟩
      rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
      refine ENNReal.mul_lt_mul_left ?_ ENNReal.ofReal_ne_top
        (ENNReal.pow_lt_pow_left Fintype.card_ne_zero ((ENNReal.ofReal_lt_ofReal_iff h0).2 hx))
      exact (ENNReal.ofReal_pos.2 (div_pos (by positivity)
        (Real.Gamma_pos_of_pos (by positivity)))).ne'

/-- The radius of the ball `D^*`: `|B(0, r)| = |D|` for `r = (d |D| / ω_{d-1})^{1/d}`. -/
theorem volume_ball_rearrangement (hd : 0 < d) {V : ℝ} (hV : 0 ≤ V) :
    volume (ball (0 : Euc d) ((d * V / sphereArea d) ^ (1 / (d : ℝ)))) = ENNReal.ofReal V := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  have hG : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hω : 0 < sphereArea d :=
    mul_pos (Nat.cast_pos.2 hd) (div_pos (by positivity) hG)
  have hx : 0 ≤ d * V / sphereArea d := div_nonneg (mul_nonneg (Nat.cast_nonneg d) hV) hω.le
  have hsqrt : √π ^ d = π ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    ring_nf
  rw [EuclideanSpace.volume_ball, Fintype.card_fin,
    ← ENNReal.ofReal_pow (Real.rpow_nonneg hx _), one_div, Real.rpow_inv_natCast_pow hx hd.ne',
    ← ENNReal.ofReal_mul hx, hsqrt]
  congr 1
  have hπ : π ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  rw [sphereArea]
  field_simp

/-- Among the sets of a given finite measure, the ball has the largest energy `I_ν^D(t)`,
`0 < t < d`. -/
theorem contEnergy_le_ball {D : Set (Euc d)} (hD : MeasurableSet D) {r : ℝ}
    (hr : volume (ball (0 : Euc d) r) = volume D) {t : ℝ} (ht : 0 < t)
    (htd : t < d) (Λ : Submodule ℤ (Euc d)) :
    contEnergy (dualMeasure Λ) D t ≤ contEnergy (dualMeasure Λ) (ball 0 r) t := by
  have hd : 0 < d := by exact_mod_cast ht.trans htd
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  suffices h : ∫ x in D, ∫ y in D, ‖x - y‖ ^ (-t) ≤
      ∫ x in ball (0 : Euc d) r, ∫ y in ball (0 : Euc d) r, ‖x - y‖ ^ (-t) by
    simp only [contEnergy, dualMeasure, Measure.restrict_smul, integral_smul_measure,
      smul_eq_mul, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg
  set F : Euc d × Euc d → ℝ := fun p ↦ ‖p.1 - p.2‖ ^ (-t)
  have hFm : Measurable F := (measurable_fst.sub measurable_snd).norm.pow_const _
  have hF0 : ∀ p, 0 ≤ F p := fun p ↦ Real.rpow_nonneg (norm_nonneg _) _
  -- the inequality for the integrals in `ℝ≥0∞`
  have hle : ∫⁻ p, ENNReal.ofReal (F p) ∂(volume.restrict D).prod (volume.restrict D) ≤
      ∫⁻ p, ENNReal.ofReal (F p)
        ∂(volume.restrict (ball (0 : Euc d) r)).prod (volume.restrict (ball (0 : Euc d) r)) := by
    have hFm' : Measurable fun p ↦ ENNReal.ofReal (F p) := ENNReal.measurable_ofReal.comp hFm
    rw [lintegral_prod _ hFm'.aemeasurable, lintegral_prod _ hFm'.aemeasurable]
    have hae : ∀ S : Set (Euc d), ∫⁻ x in S, ∫⁻ y in S, ENNReal.ofReal (F (x, y)) =
        ∫⁻ x in S, ∫⁻ y in S, ENNReal.ofReal ‖x - y‖ ^ (-t) := by
      intro S
      refine lintegral_congr fun x ↦ lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume x)] with y hy
      exact (ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hy.symm))).symm
    rw [hae, hae]
    have key : ∀ S : Set (Euc d), MeasurableSet S →
        ∫⁻ x, ∫⁻ y, S.indicator 1 x * S.indicator 1 y * ENNReal.ofReal ‖x - y‖ ^ (-t) =
          ∫⁻ x in S, ∫⁻ y in S, ENNReal.ofReal ‖x - y‖ ^ (-t) := by
      intro S hS
      rw [← lintegral_indicator hS]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ S
      · simp only [indicator_of_mem hx, Pi.one_apply, one_mul]
        rw [← lintegral_indicator hS]
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : y ∈ S <;> simp [hy]
      · simp [hx]
    have h2 := theorem2 (f := D.indicator 1) (g := D.indicator 1)
      (H := fun ρ ↦ ENNReal.ofReal ρ ^ (-t))
      (measurable_one.indicator hD) (measurable_one.indicator hD) (fun a _ b _ hab ↦ by
        simp only [ENNReal.rpow_neg]
        exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hab) ht.le))
    rw [rearrangement_indicator_one hr] at h2
    rwa [key D hD, key _ measurableSet_ball] at h2
  have hBint : Integrable F
      ((volume.restrict (ball (0 : Euc d) r)).prod (volume.restrict (ball (0 : Euc d) r))) := by
    rw [Measure.prod_restrict]
    exact integrableOn_norm_sub_rpow isBounded_ball measurableSet_ball htd
  have hfin := hBint.lintegral_lt_top
  have hDint : Integrable F ((volume.restrict D).prod (volume.restrict D)) := by
    refine ⟨hFm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall hF0)]
    exact hle.trans_lt hfin
  change ∫ x in D, ∫ y in D, F (x, y) ≤
    ∫ x in ball (0 : Euc d) r, ∫ y in ball (0 : Euc d) r, F (x, y)
  rw [← integral_prod F hDint, ← integral_prod F hBint,
    integral_eq_lintegral_of_nonneg_ae (.of_forall hF0) hFm.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall hF0) hFm.aestronglyMeasurable]
  exact ENNReal.toReal_mono hfin.ne hle

end PeriodicRiesz
