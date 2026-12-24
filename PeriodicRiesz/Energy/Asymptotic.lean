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
  sorry

/-- The sets of frequencies of Definition 2 exist: `Λ^* ∩ N^{1/d} D` is finite for a bounded `D`. -/
theorem exists_frequencies {D : Set (Euc d)} (hD : Bornology.IsBounded D) :
    ∃ κ : ℕ → Finset (Euc d), ∀ N w,
      w ∈ κ N ↔ w ∈ dualLattice (latticeOf b) ∧ w ∈ (N : ℝ) ^ (1 / (d : ℝ)) • D := by
  sorry

variable {D : Set (Euc d)} {κ : ℕ → Finset (Euc d)}

/-- The number `t_N` of points satisfies `t_N / N → 1`. -/
theorem tendsto_card_frequencies (hd : 0 < d) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hf : volume (frontier D) = 0) (hv : ZLattice.covolume (latticeOf b) * volume.real D = 1)
    (hκ : ∀ N w, w ∈ κ N ↔
      w ∈ dualLattice (latticeOf b) ∧ w ∈ (N : ℝ) ^ (1 / (d : ℝ)) • D) :
    Tendsto (fun N ↦ ((κ N).card : ℝ) / N) atTop (𝓝 1) := by
  sorry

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
  sorry

end PeriodicRiesz
