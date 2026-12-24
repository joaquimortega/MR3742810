/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Potential.Basic
import PeriodicRiesz.Potential.DivisionPoints
import PeriodicRiesz.Potential.ShortVector

/-!
# The Epstein zeta function

The properties of `ζ_Λ(s) = ∑_{v ∈ Λ \ {0}} |v|^{-s}` stated in Section 1.3 and Remark 2: analytic
continuation, value at `0`, residue at `d`, the relation with the periodic Riesz potential on the
points of `m⁻¹ Λ`, and the positivity result of Terras.
-/

public section

open MeasureTheory Metric Set Filter Module Topology
open scoped ENNReal Real

namespace PeriodicRiesz

variable {d : ℕ} (Λ : Submodule ℤ (Euc d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- `ζ_Λ(s) = ∑_{v ∈ Λ \ {0}} |v|^{-s}` for `Re s > d`. -/
theorem epsteinZeta_eq_tsum {s : ℂ} (hs : (d : ℝ) < s.re) :
    epsteinZeta Λ s = ∑' v : {v : Λ // v ≠ 0}, ((‖(v : Euc d)‖ : ℝ) : ℂ) ^ (-s) := by
  sorry

/-- The Epstein zeta function is holomorphic in `ℂ \ {d}`. -/
theorem differentiableOn_epsteinZeta : DifferentiableOn ℂ (epsteinZeta Λ) {(d : ℂ)}ᶜ := by
  sorry

/-- `ζ_Λ(0) = -1`. -/
theorem epsteinZeta_zero : epsteinZeta Λ 0 = -1 := by
  sorry

/-- The residue of `ζ_Λ` at `d` is `2π^{d/2} / (Γ(d/2) |Λ|) = ω_{d-1} / |Λ|`. -/
theorem tendsto_sub_mul_epsteinZeta (hd : 0 < d) :
    Tendsto (fun s : ℂ ↦ (s - d) * epsteinZeta Λ s) (𝓝[≠] (d : ℂ))
      (𝓝 ((sphereArea d * (ZLattice.covolume Λ)⁻¹ : ℝ) : ℂ)) := by
  sorry

/-- For real `s` the values of `ζ_Λ` are real. -/
theorem epsteinZeta_im (s : ℝ) : (epsteinZeta Λ s).im = 0 := by
  sorry

/-- The sum of `F_{s,Λ}` over the points of `m⁻¹ Λ`, different from `0` modulo `Λ`. The finite set
`R` has exactly one representative of each class of `m⁻¹ Λ / Λ` different from `Λ`. -/
theorem sum_periodicRiesz_division_points (hd : 0 < d) {m : ℕ} (hm : 0 < m) {R : Finset (Euc d)}
    (hR : ∀ x ∈ R, (m : ℝ) • x ∈ Λ ∧ x ∉ Λ)
    (hR' : ∀ y, (m : ℝ) • y ∈ Λ → y ∉ Λ → ∃! x, x ∈ R ∧ y - x ∈ Λ) {s : ℂ} (hs : s ≠ d) :
    ∑ x ∈ R, periodicRiesz Λ s x = ((m : ℂ) ^ s - 1) * epsteinZeta Λ s +
      R.card * (2 * (π : ℂ) ^ ((d : ℂ) / 2) * ((ZLattice.covolume Λ : ℝ) : ℂ)⁻¹ /
        (Complex.Gamma (s / 2) * (d - s))) := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hconn : IsPreconnected ({(d : ℂ)}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) _).isPreconnected
  have hL : DifferentiableOn ℂ (fun s ↦ ∑ x ∈ R, periodicRiesz Λ s x) {(d : ℂ)}ᶜ :=
    (Differentiable.fun_sum fun x hx ↦
      differentiable_periodicRiesz Λ (hR x hx).2).differentiableOn
  have hrhs : DifferentiableOn ℂ (fun s ↦ ((m : ℂ) ^ s - 1) * epsteinZeta Λ s +
      R.card * (2 * (π : ℂ) ^ ((d : ℂ) / 2) * ((ZLattice.covolume Λ : ℝ) : ℂ)⁻¹ /
        (Complex.Gamma (s / 2) * (d - s)))) {(d : ℂ)}ᶜ := by
    have hpow : Differentiable ℂ fun s : ℂ ↦ (m : ℂ) ^ s - 1 :=
      (differentiable_id.const_cpow (.inl hm0)).sub_const 1
    have hgamma : Differentiable ℂ fun s : ℂ ↦ (Complex.Gamma (s / 2))⁻¹ :=
      Complex.differentiable_one_div_Gamma.comp (differentiable_id.div_const 2)
    have hpole : DifferentiableOn ℂ (fun s : ℂ ↦ ((d : ℂ) - s)⁻¹) {(d : ℂ)}ᶜ :=
      (differentiableOn_id.const_sub _).inv fun z hz ↦ sub_ne_zero.mpr (Ne.symm hz)
    refine (hpow.differentiableOn.mul (differentiableOn_epsteinZeta Λ)).add
      (DifferentiableOn.const_mul ?_ _)
    simp only [div_eq_mul_inv _ (Complex.Gamma _ * _), mul_inv]
    exact (hgamma.differentiableOn.mul hpole).const_mul _
  have hz₀ : (d : ℂ) + 1 ∈ ({(d : ℂ)}ᶜ : Set ℂ) := by simp
  have hhalf : ∀ᶠ z : ℂ in 𝓝 ((d : ℂ) + 1), (d : ℝ) < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  refine (hL.analyticOnNhd isOpen_compl_singleton).eqOn_of_preconnected_of_eventuallyEq
    (hrhs.analyticOnNhd isOpen_compl_singleton) hconn hz₀ ?_ hs
  filter_upwards [hhalf] with z hz
  rw [Finset.sum_congr rfl fun x hx ↦ periodicRiesz_eq_epsteinHurwitz_add Λ hz (hR x hx).2,
    Finset.sum_add_distrib, sum_epsteinHurwitz_division_points Λ hm hR hR' hz,
    epsteinZeta_eq_tsum Λ hz, Finset.sum_const, nsmul_eq_mul]

/-- **Terras.** If `0 < δ < 1` and `d` is large, then `ζ_Λ(δ d) > 0` for every lattice of `ℝ^d` with
`|Λ| = 1` and a vector `v ≠ 0` with `|v|² ≤ δ d / (2πe)`. The condition printed in Remark 2 is
`|v|² ≤ δ² d / (πe)`, see `NOTEBOOK.md`. -/
theorem epsteinZeta_pos_of_short_vector {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ d : ℕ in atTop, ∀ (Λ : Submodule ℤ (Euc d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ],
      ZLattice.covolume Λ = 1 →
      (∃ v ∈ Λ, v ≠ 0 ∧ ‖v‖ ^ 2 ≤ δ * d / (2 * π * Real.exp 1)) →
      0 < (epsteinZeta Λ ((δ * d : ℝ) : ℂ)).re :=
  eventually_re_epsteinZeta_pos hδ hδ1

end PeriodicRiesz
