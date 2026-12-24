/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Energy.Asymptotic
public import PeriodicRiesz.Potential.Epstein
public import PeriodicRiesz.Special.BallEnergy

/-!
# The upper bound for the minimal energy

Section 2.1 and Remark 2 of the paper. The constant `C_{s,d}` is the one of the asymptotic formula
(2) of Hardin, Saff, Simanek and Su. We do not prove that it exists: `HasSecondOrderTerm Λ s C` is
the hypothesis that (2) holds with the constant `C`. The bound `minEnergy_le_constA` does not need
it.
-/

public section

open MeasureTheory Metric Set Filter Module Topology Asymptotics
open scoped ENNReal Real

namespace PeriodicRiesz

variable {d : ℕ} {s : ℝ}

/-- The energies of the configurations of `n` points are bounded below. -/
theorem bddBelow_energy (Λ : Submodule ℤ (Euc d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hs : 0 < s) (n : ℕ) :
    BddBelow (range fun ω : {ω : Fin n → Euc d // ∀ i j, i ≠ j → ω i - ω j ∉ Λ} ↦
      energy Λ s ω.val) := by
  sorry

/-- `ℰ_{s,Λ}(t) ≤ 𝔼 E_{s,Λ}(ω)`, for the process with the `t` frequencies `κ`. -/
theorem minEnergy_le_integral_energy (b : Basis (Fin d) ℝ (Euc d)) (hs : 0 < s) (hsd : s < d)
    {κ : Finset (Euc d)} (hκ : (κ : Set (Euc d)) ⊆ dualLattice (latticeOf b)) :
    minEnergy (latticeOf b) s κ.card ≤
      ∫ ω, energy (latticeOf b) s ω ∂dppMeasure (torusMeasure b) (latticeKernel κ) κ.card := by
  sorry

/-- `ℰ_{s,Λ}(n) / (n (n - 1))` does not decrease with `n`. -/
theorem minEnergy_div_mono (Λ : Submodule ℤ (Euc d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hd : 0 < d) (hs : 0 < s) {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    minEnergy Λ s m / (m * (m - 1)) ≤ minEnergy Λ s n / (n * (n - 1)) := by
  sorry

/-- Section 2.1: `C_{s,d} ≤ -π^{s-d/2} Γ((d-s)/2) / (Γ(s/2) |Λ|^{1-s/d}) I_ν^D(d - s)` for every
bounded measurable `D` with `|D| |Λ| = 1`. -/
theorem secondOrderTerm_le_contEnergy (b : Basis (Fin d) ℝ (Euc d)) (hs : 0 < s) (hsd : s < d)
    {C : ℝ} (hC : HasSecondOrderTerm (latticeOf b) s C) {D : Set (Euc d)} (hD : MeasurableSet D)
    (hDb : Bornology.IsBounded D)
    (hv : ZLattice.covolume (latticeOf b) * volume.real D = 1) :
    C ≤ -(π ^ (s - (d : ℝ) / 2) * Real.Gamma ((d - s) / 2) /
        (Real.Gamma (s / 2) * ZLattice.covolume (latticeOf b) ^ (1 - s / d)) *
        contEnergy (dualMeasure (latticeOf b)) D (d - s)) := by
  sorry

/-- Section 2.1 with the ball: `C_{s,d} ≤ A_{s,d}`. -/
theorem secondOrderTerm_le_constA (b : Basis (Fin d) ℝ (Euc d)) (hs : 0 < s) (hsd : s < d)
    {C : ℝ} (hC : HasSecondOrderTerm (latticeOf b) s C) : C ≤ constA d s := by
  sorry

/-- The bound of Section 2.1 without the asymptotic formula (2): for every `ε > 0` and every large
`n`, `ℰ_{s,Λ}(n) ≤ 2π^{d/2} |Λ|⁻¹ / (Γ(s/2) (d - s)) n² + (A_{s,d} |Λ|^{-s/d} + ε) n^{1+s/d}`. -/
theorem minEnergy_le_constA (b : Basis (Fin d) ℝ (Euc d)) (hs : 0 < s) (hsd : s < d) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, minEnergy (latticeOf b) s n ≤ meanConst (latticeOf b) s * (n : ℝ) ^ 2 +
      (constA d s * ZLattice.covolume (latticeOf b) ^ (-(s / d)) + ε) * (n : ℝ) ^ (1 + s / d) := by
  sorry

/-- The bound of Hardin, Saff, Simanek and Su in Section 1.3: `C_{s,d} ≤ ζ_Λ(s)` if `|Λ| = 1`. -/
theorem secondOrderTerm_le_epsteinZeta (b : Basis (Fin d) ℝ (Euc d)) (hs : 0 < s) (hsd : s < d)
    (hΛ : ZLattice.covolume (latticeOf b) = 1) {C : ℝ}
    (hC : HasSecondOrderTerm (latticeOf b) s C) :
    C ≤ (epsteinZeta (latticeOf b) s).re := by
  sorry

/-- Section 1.3: `C_{s,d} < 0`. -/
theorem secondOrderTerm_neg (b : Basis (Fin d) ℝ (Euc d)) (hs : 0 < s) (hsd : s < d) {C : ℝ}
    (hC : HasSecondOrderTerm (latticeOf b) s C) : C < 0 := by
  sorry

/-! ### Remark 2 -/

/-- `A_{0,d} = -1`. -/
theorem constA_zero (hd : 0 < d) : constA d 0 = -1 := by
  sorry

/-- The residue of `A_{s,d}` at `d` is `ω_{d-1}`. -/
theorem tendsto_sub_mul_constA (hd : 0 < d) :
    Tendsto (fun s : ℝ ↦ (s - d) * constA d s) (𝓝[≠] (d : ℝ)) (𝓝 (sphereArea d)) := by
  sorry

/-- `A_{s,d} < 0` for `0 < s < d`. -/
theorem constA_neg (hs : 0 < s) (hsd : s < d) : constA d s < 0 := by
  sorry

end PeriodicRiesz
