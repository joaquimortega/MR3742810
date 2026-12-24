/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Potential.Lattice

/-!
# Riemann sums for the Riesz energy of a domain

The limit (5) in the proof of Proposition 2: for a bounded set `D` whose boundary has measure zero,
the normalized double sum of `|w - w'|^{-t}` over the points `w ≠ w'` of a lattice `L` in `N^{1/d}
D` tends to the energy of `D`. The lattice `L` is the dual lattice of the paper.
-/

public section

open MeasureTheory Metric Set Filter Module Topology Pointwise
open scoped ENNReal Real

namespace PeriodicRiesz

variable {d : ℕ} (L : Submodule ℤ (Euc d)) [DiscreteTopology L] [IsZLattice ℝ L]

/-- The kernel `|x - y|^{-t}`, `0 ≤ t < d`, is integrable on `D × D` for a bounded `D`. -/
theorem integrableOn_norm_sub_rpow {D : Set (Euc d)} (hD : Bornology.IsBounded D)
    (hm : MeasurableSet D) {t : ℝ} (ht : t < d) :
    IntegrableOn (fun p : Euc d × Euc d ↦ ‖p.1 - p.2‖ ^ (-t)) (D ×ˢ D) (volume.prod volume) := by
  sorry

/-- A dilation of a bounded set has finitely many points of the lattice. -/
theorem finite_inter_smul {D : Set (Euc d)} (hD : Bornology.IsBounded D) (r : ℝ) :
    ((L : Set (Euc d)) ∩ r • D).Finite := by
  sorry

/-- `#(L ∩ N^{1/d} D) / N → |D| / |L|`. -/
theorem tendsto_card_div (hd : 0 < d) {D : Set (Euc d)} (hD : Bornology.IsBounded D)
    (hm : MeasurableSet D) (hf : volume (frontier D) = 0) {κ : ℕ → Finset (Euc d)}
    (hκ : ∀ N w, w ∈ κ N ↔ w ∈ L ∧ w ∈ (N : ℝ) ^ (1 / (d : ℝ)) • D) :
    Tendsto (fun N ↦ ((κ N).card : ℝ) / N) atTop (𝓝 (volume.real D / ZLattice.covolume L)) := by
  sorry

/-- The limit (5) for a bounded continuous kernel, with the diagonal included. -/
theorem tendsto_sum_sum_of_continuous (hd : 0 < d) {D : Set (Euc d)} (hD : Bornology.IsBounded D)
    (hm : MeasurableSet D) (hf : volume (frontier D) = 0) {κ : ℕ → Finset (Euc d)}
    (hκ : ∀ N w, w ∈ κ N ↔ w ∈ L ∧ w ∈ (N : ℝ) ^ (1 / (d : ℝ)) • D) {g : Euc d → ℝ}
    (hg : Continuous g) :
    Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹ *
        ∑ w ∈ κ N, ∑ w' ∈ κ N, g ((N : ℝ) ^ (-(1 / (d : ℝ))) • (w - w'))) atTop
      (𝓝 ((ZLattice.covolume L ^ 2)⁻¹ * ∫ x in D, ∫ y in D, g (x - y))) := by
  sorry

/-- The part of the sum near the diagonal: `∑_{w ∈ L, 0 < |w| ≤ R} |w|^{-t} ≤ C R^{d-t}`. -/
theorem exists_sum_norm_rpow_le {t : ℝ} (ht : 0 < t) (htd : t < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ) (S : Finset (Euc d)), 0 < R →
      (∀ w ∈ S, w ∈ L ∧ w ≠ 0 ∧ ‖w‖ ≤ R) → ∑ w ∈ S, ‖w‖ ^ (-t) ≤ C * R ^ (d - t) := by
  sorry

/-- **The limit (5)**: for `0 < t < d`, `N^{-2} ∑_{w ≠ w' ∈ L ∩ N^{1/d} D} |N^{-1/d} (w - w')|^{-t}
→ |L|⁻² ∫_{D × D} |x - y|^{-t} dx dy`. -/
theorem tendsto_sum_sum_norm_rpow {D : Set (Euc d)} (hD : Bornology.IsBounded D)
    (hm : MeasurableSet D) (hf : volume (frontier D) = 0) {κ : ℕ → Finset (Euc d)}
    (hκ : ∀ N w, w ∈ κ N ↔ w ∈ L ∧ w ∈ (N : ℝ) ^ (1 / (d : ℝ)) • D) {t : ℝ} (ht : 0 < t)
    (htd : t < d) :
    Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹ * ∑ w ∈ κ N, ∑ w' ∈ κ N with w' ≠ w,
        ‖(N : ℝ) ^ (-(1 / (d : ℝ))) • (w - w')‖ ^ (-t)) atTop
      (𝓝 ((ZLattice.covolume L ^ 2)⁻¹ * ∫ x in D, ∫ y in D, ‖x - y‖ ^ (-t))) := by
  sorry

end PeriodicRiesz
