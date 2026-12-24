/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Energy.RiemannSum
public import PeriodicRiesz.Rearrangement.OneDim
public import TauCeti.MeasureTheory.Function.SchwarzRearrangement
public import TauCeti.MeasureTheory.Measure.Lebesgue.Steiner.Convergence

/-!
# Riesz's rearrangement inequality

Theorem 2 of the paper, and its consequence for the energy of a domain: among the sets of a given
measure the ball has the largest energy. The proof uses Steiner symmetrizations, whose convergence
to a ball is in Tau Ceti.
-/

public section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal Real

namespace PeriodicRiesz

variable {d : ℕ}

/-- The rearrangement of the paper is the Schwarz rearrangement of Tau Ceti. -/
theorem rearrangement_eq_schwarzRearrangement (f : Euc d → ℝ≥0∞) :
    rearrangement f = TauCeti.schwarzRearrangement volume f := by
  funext x
  rw [TauCeti.schwarzRearrangement_eq_schwarzProfile, TauCeti.schwarzProfile_def]
  rfl

/-- A Steiner symmetrization of both sets does not decrease the interaction of `A` and `B` for the
kernel `𝟙_{|x - y| < r}`. -/
theorem interaction_le_steinerSymmetrization {A B : Set (Euc d)} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (r : ℝ) (e : Euc d) (he : ‖e‖ = 1) :
    ∫⁻ x in A, volume (B ∩ ball x r) ≤
      ∫⁻ x in TauCeti.steinerSymmetrization e he A,
        volume (TauCeti.steinerSymmetrization e he B ∩ ball x r) := by
  sorry

/-- Riesz's inequality for the indicators of two sets of finite measure and of a ball. -/
theorem riesz_ball {A B : Set (Euc d)} (hA : MeasurableSet A) (hB : MeasurableSet B) {rA rB : ℝ}
    (hrA : volume (ball (0 : Euc d) rA) = volume A) (hrB : volume (ball (0 : Euc d) rB) = volume B)
    (r : ℝ) :
    ∫⁻ x in A, volume (B ∩ ball x r) ≤
      ∫⁻ x in ball (0 : Euc d) rA, volume (ball (0 : Euc d) rB ∩ ball x r) := by
  sorry

/-- **Theorem 2** (Riesz's rearrangement inequality). For measurable `f, g ≥ 0` on `ℝ^d` and a
nonincreasing `H ≥ 0`, `∫∫ f(x) g(y) H(|x - y|) dx dy ≤ ∫∫ f^*(x) g^*(y) H(|x - y|) dx dy`, where
`f^*` and `g^*` are the symmetric decreasing rearrangements. -/
theorem theorem2 {f g : Euc d → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) {H : ℝ → ℝ≥0∞}
    (hH : AntitoneOn H (Ici 0)) :
    ∫⁻ x, ∫⁻ y, f x * g y * H ‖x - y‖ ≤
      ∫⁻ x, ∫⁻ y, rearrangement f x * rearrangement g y * H ‖x - y‖ := by
  sorry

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
  sorry

/-- Among the sets of a given finite measure, the ball has the largest energy `I_ν^D(t)`,
`0 < t < d`. -/
theorem contEnergy_le_ball {D : Set (Euc d)} (hD : MeasurableSet D) {r : ℝ}
    (hr : volume (ball (0 : Euc d) r) = volume D) {t : ℝ} (ht : 0 < t)
    (htd : t < d) (Λ : Submodule ℤ (Euc d)) :
    contEnergy (dualMeasure Λ) D t ≤ contEnergy (dualMeasure Λ) (ball 0 r) t := by
  sorry

end PeriodicRiesz
