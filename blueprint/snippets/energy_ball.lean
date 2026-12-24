import PeriodicRiesz.Special.BallEnergy
open MeasureTheory Metric Set PeriodicRiesz
open scoped ENNReal Real
variable {d : ℕ}
-- the energy inequality without boundedness, as an inequality of lintegrals, from `theorem2`
example {D : Set (Euc d)} (hD : MeasurableSet D) {r : ℝ}
    (hr : volume (ball (0 : Euc d) r) = volume D) {t : ℝ} (ht : 0 < t) (hd : 0 < d) :
    ∫⁻ x in D, ∫⁻ y in D, ENNReal.ofReal ‖x - y‖ ^ (-t) ≤
      ∫⁻ x in ball (0 : Euc d) r, ∫⁻ y in ball (0 : Euc d) r, ENNReal.ofReal ‖x - y‖ ^ (-t) := by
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
  have h2 := theorem2 (f := D.indicator 1) (g := D.indicator 1) (H := fun ρ ↦ ENNReal.ofReal ρ ^ (-t))
    (measurable_one.indicator hD) (measurable_one.indicator hD) (fun a _ b _ hab ↦ by
      simp only [ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hab) ht.le))
  rw [rearrangement_indicator_one hr] at h2
  rwa [key D hD, key _ measurableSet_ball] at h2
