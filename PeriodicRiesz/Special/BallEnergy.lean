/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Special.BesselIntegral
public import PeriodicRiesz.Energy.RiemannSum
public import PeriodicRiesz.Rearrangement.Riesz
public import TauCeti.Analysis.SpecialFunctions.Bessel.Zonal.Fourier

/-!
# The energy of a ball

The first part of Proposition 3: the energy of a set in terms of the Fourier transform of its
indicator, and the energy of a ball with Bessel functions.
-/

public section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal Real FourierTransform

namespace PeriodicRiesz

variable {d : ℕ}

/-- `π^{s-d/2} Γ((d-s)/2) / Γ(s/2) ∫ |𝓕 𝟙_K(ξ)|² |ξ|^{s-d} dξ = ∫_{K × K} |x - y|^{-s} dx dy` for a
bounded measurable `K` and `0 < s < d`. -/
theorem integral_norm_sub_rpow_eq_fourier {K : Set (Euc d)} (hK : MeasurableSet K)
    (hKb : Bornology.IsBounded K) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    Integrable (fun ξ : Euc d ↦ ‖𝓕 (K.indicator (1 : Euc d → ℂ)) ξ‖ ^ 2 / ‖ξ‖ ^ (d - s)) ∧
      ∫ x in K, ∫ y in K, ‖x - y‖ ^ (-s) =
        fourierConst d s *
          ∫ ξ : Euc d, ‖𝓕 (K.indicator (1 : Euc d → ℂ)) ξ‖ ^ 2 / ‖ξ‖ ^ (d - s) := by
  sorry

/-- The Fourier transform of the indicator of a ball:
`𝓕 𝟙_{B(0, r)}(ξ) = r^{d/2} J_{d/2}(2πr|ξ|) / |ξ|^{d/2}`. -/
theorem fourier_indicator_ball (hd : 0 < d) {r : ℝ} (hr : 0 < r) {ξ : Euc d} (hξ : ξ ≠ 0) :
    𝓕 ((ball (0 : Euc d) r).indicator (1 : Euc d → ℂ)) ξ =
      ((r ^ ((d : ℝ) / 2) * realBesselJ ((d : ℝ) / 2) (2 * π * r * ‖ξ‖) / ‖ξ‖ ^ ((d : ℝ) / 2) : ℝ) :
        ℂ) := by
  sorry

/-- **Proposition 3.** Let `D = B(0, r)` with `r = (d |Λ|⁻¹ / ω_{d-1})^{1/d}`. Then `|D| |Λ| = 1`
and `π^{s-d/2} Γ((d-s)/2) / (Γ(s/2) |Λ|^{1-s/d}) I_ν^D(d - s) = d (2π (d / ω_{d-1})^{1/d})^s ∫_0^∞
J_{d/2}(t)² t^{-1-s} dt`. -/
theorem proposition3 (Λ : Submodule ℤ (Euc d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ] {s : ℝ}
    (hs : 0 < s) (hsd : s < d) {r : ℝ}
    (hr : r = (d * (ZLattice.covolume Λ)⁻¹ / sphereArea d) ^ (1 / (d : ℝ))) :
    volume.real (ball (0 : Euc d) r) * ZLattice.covolume Λ = 1 ∧
      π ^ (s - (d : ℝ) / 2) * Real.Gamma ((d - s) / 2) /
          (Real.Gamma (s / 2) * ZLattice.covolume Λ ^ (1 - s / d)) *
          contEnergy (dualMeasure Λ) (ball 0 r) (d - s) =
        d * (2 * π * (d / sphereArea d) ^ (1 / (d : ℝ))) ^ s *
          ∫ t in Ioi (0 : ℝ), realBesselJ ((d : ℝ) / 2) t ^ 2 / t ^ (1 + s) := by
  sorry

end PeriodicRiesz
