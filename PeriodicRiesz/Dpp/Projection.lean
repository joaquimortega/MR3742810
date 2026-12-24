/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Defs

/-!
# Projection kernels with finite trace

A projection kernel `K` with trace `n` is `K(x, y) = ∑_{i < n} φ_i(x) conj φ_i(y)` for an
orthonormal system `φ_1, …, φ_n`; in particular a finite trace is an integer.
-/

public section

open MeasureTheory Set Filter Topology

namespace PeriodicRiesz

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {n : ℕ} {K : X → X → ℂ}

/-- The diagonal of a projection kernel is real and nonnegative. -/
theorem IsProjectionKernel.apply_self_nonneg (hK : IsProjectionKernel μ K) (x : X) :
    0 ≤ (K x x).re ∧ (K x x).im = 0 := by
  sorry

/-- `|K(x, y)|² ≤ K(x, x) K(y, y)`. -/
theorem IsProjectionKernel.norm_sq_le (hK : IsProjectionKernel μ K) (x y : X) :
    ‖K x y‖ ^ 2 ≤ (K x x).re * (K y y).re := by
  sorry

/-- A projection kernel with trace `n` is the kernel of an orthonormal system of `n` functions. The
identity holds at every point. -/
theorem IsProjectionKernel.exists_orthonormal (hK : IsProjectionKernel μ K)
    (hn : HasTrace μ K n) :
    ∃ φ : Fin n → X → ℂ, (∀ i, Measurable (φ i)) ∧ (∀ i, MemLp (φ i) 2 μ) ∧
      (∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0) ∧
      ∀ x y, K x y = ∑ i, φ i x * star (φ i y) := by
  sorry

/-- The kernel of a finite orthonormal system is a projection kernel, and its trace is the number of
functions. -/
theorem isProjectionKernel_of_orthonormal {φ : Fin n → X → ℂ} (hm : ∀ i, Measurable (φ i))
    (hφ : ∀ i, MemLp (φ i) 2 μ)
    (ho : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0) :
    IsProjectionKernel μ (fun x y ↦ ∑ i, φ i x * star (φ i y)) ∧
      HasTrace μ (fun x y ↦ ∑ i, φ i x * star (φ i y)) n := by
  sorry

end PeriodicRiesz
