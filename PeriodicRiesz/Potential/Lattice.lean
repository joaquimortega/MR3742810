/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Defs
public import TauCeti.Algebra.Module.ZLattice.Dual

/-!
# Lattices, dual lattices and characters

Section 1.2.1 of the paper: the normalized measure of the torus, and the orthonormality of the
characters `e^{2πi⟨u, w⟩}`, `w ∈ Λ^*`.
-/

public section

open MeasureTheory Metric Set Filter Module Topology
open scoped ENNReal Real

namespace PeriodicRiesz

variable {d : ℕ}

/-- The dual lattice is the one of Tau Ceti. -/
theorem dualLattice_eq_dual (Λ : Submodule ℤ (Euc d)) : dualLattice Λ = ZLattice.dual Λ := by
  sorry

instance (Λ : Submodule ℤ (Euc d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    DiscreteTopology (dualLattice Λ) := by
  sorry

instance (Λ : Submodule ℤ (Euc d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    IsZLattice ℝ (dualLattice Λ) := by
  sorry

/-- `|Λ^*| = |Λ|⁻¹`. -/
theorem covolume_dualLattice (Λ : Submodule ℤ (Euc d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ZLattice.covolume (dualLattice Λ) = (ZLattice.covolume Λ)⁻¹ := by
  sorry

variable (b : Basis (Fin d) ℝ (Euc d))

/-- `Λ^* = (A^t)⁻¹ ℤ^d`, where the columns of `A` are the vectors of the basis. -/
theorem mem_dualLattice_latticeOf {x : Euc d} :
    x ∈ dualLattice (latticeOf b) ↔
      ∃ n : Fin d → ℤ, (Matrix.of fun i j ↦ b j i).transpose.mulVec x = fun i ↦ (n i : ℝ) := by
  sorry

/-- `|Λ| = |det A|`, where the columns of `A` are the vectors of the basis. -/
theorem covolume_latticeOf :
    ZLattice.covolume (latticeOf b) = |(Matrix.of fun i j ↦ b j i).det| := by
  sorry

instance : IsProbabilityMeasure (torusMeasure b) := by
  sorry

/-- Unfolding: the integral over the torus of a periodization is the integral over `ℝ^d` divided by
`|Λ|`. -/
theorem integral_tsum_torusMeasure {f : Euc d → ℂ} (hf : Integrable f) :
    ∫ u, ∑' v : latticeOf b, f (u + v) ∂torusMeasure b =
      ((ZLattice.covolume (latticeOf b) : ℝ) : ℂ)⁻¹ * ∫ x, f x := by
  sorry

/-- The translates of a `Λ`-periodic integrable function are integrable on the torus. -/
theorem integrable_torusMeasure_add_right {E : Type*} [NormedAddCommGroup E] {f : Euc d → E}
    (hf : ∀ v ∈ latticeOf b, ∀ x, f (x + v) = f x) (hi : Integrable f (torusMeasure b))
    (a : Euc d) : Integrable (fun u ↦ f (u + a)) (torusMeasure b) := by
  sorry

/-- The integral over the torus of a `Λ`-periodic function does not change with a translation. -/
theorem integral_torusMeasure_add_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Euc d → E} (hf : ∀ v ∈ latticeOf b, ∀ x, f (x + v) = f x) (a : Euc d) :
    ∫ u, f (u + a) ∂torusMeasure b = ∫ u, f u ∂torusMeasure b := by
  sorry

/-- The integral over the torus of a character is `0`, except for the trivial one. -/
theorem integral_exp_torusMeasure {w : Euc d} (hw : w ∈ dualLattice (latticeOf b)) :
    ∫ u, Complex.exp (2 * π * Complex.I * (inner ℝ u w : ℝ)) ∂torusMeasure b =
      if w = 0 then 1 else 0 := by
  sorry

/-- The characters `f_w(u) = e^{2πi⟨u, w⟩}`, `w ∈ Λ^*`, are orthonormal in `L²(Ω, μ)`. -/
theorem integral_exp_mul_conj_exp_torusMeasure {w w' : Euc d}
    (hw : w ∈ dualLattice (latticeOf b)) (hw' : w' ∈ dualLattice (latticeOf b)) :
    ∫ u, Complex.exp (2 * π * Complex.I * (inner ℝ u w : ℝ)) *
        star (Complex.exp (2 * π * Complex.I * (inner ℝ u w' : ℝ))) ∂torusMeasure b =
      if w = w' then 1 else 0 := by
  sorry

/-- `Δ f_w + 4π² ⟨w, w⟩ f_w = 0`. -/
theorem laplacian_exp_add (w u : Euc d) :
    Laplacian.laplacian (fun u : Euc d ↦ Complex.exp (2 * π * Complex.I * (inner ℝ u w : ℝ))) u +
      4 * π ^ 2 * (inner ℝ w w : ℝ) * Complex.exp (2 * π * Complex.I * (inner ℝ u w : ℝ)) = 0 := by
  sorry

/-- The kernel `K(u, v) = ∑_{w ∈ κ} e^{2πi⟨u - v, w⟩}`, `κ ⊆ Λ^*` finite, is a projection kernel and
its trace is the number of points of `κ`. -/
theorem isProjectionKernel_latticeKernel {κ : Finset (Euc d)}
    (hκ : (κ : Set (Euc d)) ⊆ dualLattice (latticeOf b)) :
    IsProjectionKernel (torusMeasure b) (latticeKernel κ) ∧
      HasTrace (torusMeasure b) (latticeKernel κ) κ.card := by
  sorry

end PeriodicRiesz
