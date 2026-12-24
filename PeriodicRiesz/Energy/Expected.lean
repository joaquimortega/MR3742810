/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Dpp.Process
public import PeriodicRiesz.Potential.Fourier

/-!
# The expected energy

Formula (3), Theorem 1 and Remark 1 of the paper.
-/

public section

open MeasureTheory Metric Set Filter Module Topology
open scoped ENNReal Real

namespace PeriodicRiesz

variable {d : ℕ} (b : Basis (Fin d) ℝ (Euc d)) {s : ℝ}

/-- The energy is integrable for the determinantal process of a lattice kernel. -/
theorem integrable_energy_dppMeasure (hs : 0 < s) (hsd : s < d) {κ : Finset (Euc d)}
    (hκ : (κ : Set (Euc d)) ⊆ dualLattice (latticeOf b)) :
    Integrable (energy (latticeOf b) s)
      (dppMeasure (torusMeasure b) (latticeKernel κ) κ.card) := by
  sorry

/-- The first formula of Section 2: `𝔼 E_{s,Λ}(ω) = ∫_{Ω²} (K(u, u) K(v, v) - |K(u, v)|²)
F_{s,Λ}(u - v) dμ(u) dμ(v)`. -/
theorem integral_energy_dppMeasure (hs : 0 < s) (hsd : s < d) {κ : Finset (Euc d)}
    (hκ : (κ : Set (Euc d)) ⊆ dualLattice (latticeOf b)) :
    ∫ ω, energy (latticeOf b) s ω ∂dppMeasure (torusMeasure b) (latticeKernel κ) κ.card =
      ∫ p : Euc d × Euc d, ((latticeKernel κ p.1 p.1 * latticeKernel κ p.2 p.2).re -
          ‖latticeKernel κ p.1 p.2‖ ^ 2) * (periodicRiesz (latticeOf b) s (p.1 - p.2)).re
        ∂(torusMeasure b).prod (torusMeasure b) := by
  sorry

/-- **Formula (3).** `𝔼 E_{s,Λ}(ω) = 2π^{d/2} |Λ|⁻¹ / (Γ(s/2) (d - s)) t² - ∫_Ω |K(u, 0)|²
F_{s,Λ}(u) dμ(u)`, where `t` is the number of points. -/
theorem integral_energy_dppMeasure_eq_sub (hs : 0 < s) (hsd : s < d) {κ : Finset (Euc d)}
    (hκ : (κ : Set (Euc d)) ⊆ dualLattice (latticeOf b)) :
    ∫ ω, energy (latticeOf b) s ω ∂dppMeasure (torusMeasure b) (latticeKernel κ) κ.card =
      meanConst (latticeOf b) s * (κ.card : ℝ) ^ 2 -
        ∫ u, ‖latticeKernel κ u 0‖ ^ 2 * (periodicRiesz (latticeOf b) s u).re ∂torusMeasure b := by
  sorry

/-- **Theorem 1.** The expected energy of the determinantal process with kernel
`K(u, v) = ∑_{w ∈ κ} e^{2πi⟨u - v, w⟩}`, for a finite set `κ ⊆ Λ^*` with `t` points and `0 < s < d`:
`2π^{d/2} / (Γ(s/2) (d - s) |Λ|) (t² - t) -
  π^{s-d/2} Γ((d-s)/2) / (Γ(s/2) |Λ|) ∑_{w ≠ w'} |w - w'|^{s-d}`. -/
theorem theorem1 (hs : 0 < s) (hsd : s < d) {κ : Finset (Euc d)}
    (hκ : (κ : Set (Euc d)) ⊆ dualLattice (latticeOf b)) :
    ∫ ω, energy (latticeOf b) s ω ∂dppMeasure (torusMeasure b) (latticeKernel κ) κ.card =
      2 * π ^ ((d : ℝ) / 2) / (Real.Gamma (s / 2) * (d - s) * ZLattice.covolume (latticeOf b)) *
          ((κ.card : ℝ) ^ 2 - κ.card) -
        π ^ (s - (d : ℝ) / 2) * Real.Gamma ((d - s) / 2) /
            (Real.Gamma (s / 2) * ZLattice.covolume (latticeOf b)) *
          ∑ w ∈ κ, ∑ w' ∈ κ with w' ≠ w, 1 / ‖w - w'‖ ^ (d - s) := by
  sorry

/-- **Remark 1.** The expected energy of `n` independent uniform points of `Ω` is
`2π^{d/2} |Λ|⁻¹ / (Γ(s/2) (d - s)) (n² - n)`. -/
theorem integral_energy_uniform (hs : 0 < s) (hsd : s < d) (n : ℕ) :
    ∫ ω : Fin n → Euc d, energy (latticeOf b) s ω ∂Measure.pi (fun _ ↦ torusMeasure b) =
      meanConst (latticeOf b) s * ((n : ℝ) ^ 2 - n) := by
  sorry

/-- **Remark 1.** The expected energy of the determinantal process is at most the one of the same
number of independent uniform points. -/
theorem integral_energy_dppMeasure_le_uniform (hs : 0 < s) (hsd : s < d) {κ : Finset (Euc d)}
    (hκ : (κ : Set (Euc d)) ⊆ dualLattice (latticeOf b)) :
    ∫ ω, energy (latticeOf b) s ω ∂dppMeasure (torusMeasure b) (latticeKernel κ) κ.card ≤
      ∫ ω : Fin κ.card → Euc d, energy (latticeOf b) s ω
        ∂Measure.pi (fun _ ↦ torusMeasure b) := by
  sorry

/-- **Remark 1**, two points: among the sets `κ = {w, w'} ⊆ Λ^*` the sum of Theorem 1 is maximal
exactly when `w - w'` is a shortest nonzero vector of `Λ^*`. -/
theorem sum_pair_maximal_iff (hsd : s < d) {w w' : Euc d} (hne : w ≠ w')
    (hw : w ∈ dualLattice (latticeOf b)) (hw' : w' ∈ dualLattice (latticeOf b)) :
    (∀ z ∈ dualLattice (latticeOf b), ∀ z' ∈ dualLattice (latticeOf b), z ≠ z' →
        ∑ p ∈ {z, z'}, ∑ q ∈ {z, z'} with q ≠ p, 1 / ‖p - q‖ ^ (d - s) ≤
          ∑ p ∈ {w, w'}, ∑ q ∈ {w, w'} with q ≠ p, 1 / ‖p - q‖ ^ (d - s)) ↔
      ∀ z ∈ dualLattice (latticeOf b), z ≠ 0 → ‖w - w'‖ ≤ ‖z‖ := by
  sorry

end PeriodicRiesz
