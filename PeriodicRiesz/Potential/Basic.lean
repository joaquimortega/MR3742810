/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Potential.Lattice
public import TauCeti.Analysis.Fourier.Poisson.Lattice

/-!
# The periodic Riesz potential

Section 1.1 of the paper: convergence of the sums in (1), analytic continuation of the
Epstein–Hurwitz zeta function `ζ_Λ(s; x)`, and the properties of `F_{s,Λ}` that the definition of
the energies needs.
-/

public section

open MeasureTheory Metric Set Filter Module Topology
open scoped ENNReal Real

namespace PeriodicRiesz

variable {d : ℕ} (Λ : Submodule ℤ (Euc d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- For `Re s > d` the series `ζ_Λ(s; x) = ∑_v |x + v|^{-s}` converges absolutely. -/
theorem summable_norm_epsteinHurwitz {s : ℂ} (hs : (d : ℝ) < s.re) (x : Euc d) :
    Summable fun v : Λ ↦ ‖((‖x + v‖ : ℝ) : ℂ) ^ (-s)‖ := by
  sorry

/-- For `s ≤ d` the series `∑_v |x + v|^{-s}` diverges for all `x`. -/
theorem not_summable_norm_rpow (hd : 0 < d) {s : ℝ} (hs : s ≤ d) (x : Euc d) :
    ¬ Summable fun v : Λ ↦ ‖x + v‖ ^ (-s) := by
  sorry

/-- The first sum in (1) converges absolutely, for all `s` and `x`. -/
theorem summable_norm_nearTerm (s : ℂ) (x : Euc d) :
    Summable fun v : Λ ↦ ‖nearTerm s ‖x + v‖‖ := by
  sorry

/-- The second sum in (1) converges absolutely, uniformly in `x`. -/
theorem summable_norm_farTerm (s : ℂ) :
    Summable fun w : {w : dualLattice Λ // w ≠ 0} ↦ ‖farTerm d s ‖(w : Euc d)‖‖ := by
  sorry

/-- For a fixed `x ∉ Λ`, `F_{s,Λ}(x)` is an entire function of `s`. -/
theorem differentiable_periodicRiesz {x : Euc d} (hx : x ∉ Λ) :
    Differentiable ℂ fun s ↦ periodicRiesz Λ s x := by
  sorry

/-- `F_{s,Λ}(x) = ζ_Λ(s; x) + 2π^{d/2} |Λ|⁻¹ / (Γ(s/2) (d - s))` for `Re s > d`. With
`differentiable_periodicRiesz` this is the analytic continuation of `ζ_Λ(s; x)` to `ℂ \ {d}`. -/
theorem periodicRiesz_eq_epsteinHurwitz_add {s : ℂ} (hs : (d : ℝ) < s.re) {x : Euc d}
    (hx : x ∉ Λ) :
    periodicRiesz Λ s x = epsteinHurwitz Λ s x +
      2 * (π : ℂ) ^ ((d : ℂ) / 2) * ((ZLattice.covolume Λ : ℝ) : ℂ)⁻¹ /
        (Complex.Gamma (s / 2) * (d - s)) := by
  sorry

variable {Λ}

/-- `F_{s,Λ}` is `Λ`-periodic. -/
theorem periodicRiesz_add_mem (s : ℂ) (x : Euc d) {v : Euc d} (hv : v ∈ Λ) :
    periodicRiesz Λ s (x + v) = periodicRiesz Λ s x := by
  sorry

/-- `F_{s,Λ}` is even. -/
theorem periodicRiesz_neg (s : ℂ) (x : Euc d) : periodicRiesz Λ s (-x) = periodicRiesz Λ s x := by
  sorry

/-- For real `s` the values of `F_{s,Λ}` are real. -/
theorem periodicRiesz_im (s : ℝ) (x : Euc d) : (periodicRiesz Λ s x).im = 0 := by
  sorry

/-- `F_{s,Λ}` is continuous outside of the lattice. -/
theorem continuousOn_periodicRiesz (s : ℂ) :
    ContinuousOn (periodicRiesz Λ s) (Λ : Set (Euc d))ᶜ := by
  sorry

/-- For `s > 0`, `F_{s,Λ}` tends to `+∞` at the points of the lattice. This is why the energy of a
configuration with two points equal modulo `Λ` is `+∞`. -/
theorem tendsto_periodicRiesz_nhdsWithin {s : ℝ} (hs : 0 < s) {v : Euc d} (hv : v ∈ Λ) :
    Tendsto (fun x ↦ (periodicRiesz Λ s x).re) (𝓝[≠] v) atTop := by
  sorry

/-- For `s > 0`, `F_{s,Λ}` is bounded below. -/
theorem exists_le_periodicRiesz_re {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, ∀ x, C ≤ (periodicRiesz Λ s x).re := by
  sorry

/-- `F_{s,Λ}` is a measurable function. -/
theorem measurable_periodicRiesz (s : ℂ) : Measurable (periodicRiesz Λ s) := by
  sorry

end PeriodicRiesz
