/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Potential.Lattice

/-!
# The examples of Section 1.2.2

The lattice `ℤ^d`: the kernel of a cube of frequencies is a product of Dirichlet kernels, and the
characters with frequencies on a sphere span an eigenspace of the Laplacian.
-/

public section

open MeasureTheory Metric Set Filter Module Topology
open scoped ENNReal Real

namespace PeriodicRiesz

variable {d : ℕ}

/-- The vector of `ℝ^d` with integer coordinates `n`. -/
@[expose] noncomputable def intVec (n : Fin d → ℤ) : Euc d := WithLp.toLp 2 fun i ↦ (n i : ℝ)

/-- The standard basis of `ℝ^d`; its lattice is `ℤ^d`. -/
@[expose] noncomputable def stdBasis (d : ℕ) : Basis (Fin d) ℝ (Euc d) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis

/-- The lattice of the standard basis is `ℤ^d`. -/
theorem mem_latticeOf_stdBasis {x : Euc d} :
    x ∈ latticeOf (stdBasis d) ↔ ∃ n : Fin d → ℤ, x = intVec n := by
  sorry

/-- `ℤ^d` is its own dual. -/
theorem dualLattice_stdBasis : dualLattice (latticeOf (stdBasis d)) = latticeOf (stdBasis d) := by
  sorry

/-- The frequencies `λ ∈ ℤ^d` with `‖λ‖_∞ ≤ N`. -/
@[expose] noncomputable def cubeFrequencies (d N : ℕ) : Finset (Euc d) :=
  (Finset.Icc (fun _ : Fin d ↦ -(N : ℤ)) fun _ ↦ (N : ℤ)).map
    ⟨intVec, fun m n h ↦ funext fun i ↦ by simpa [intVec] using congrArg (fun x : Euc d ↦ x i) h⟩

/-- The process with the frequencies of the cube has `(2N + 1)^d` points. -/
theorem card_cubeFrequencies (N : ℕ) : (cubeFrequencies d N).card = (2 * N + 1) ^ d := by
  sorry

/-- The kernel of the cube `‖λ‖_∞ ≤ N` is `∏_j D_N(u_j - v_j)`, with
`D_N(x) = sin((2N + 1)πx) / sin(πx)`. The paper prints `sin((N + 1/2)x) / sin(x/2)`, the Dirichlet
kernel for the period `2π`. -/
theorem latticeKernel_cubeFrequencies (N : ℕ) {u v : Euc d} (h : ∀ j, ∀ k : ℤ, u j - v j ≠ k) :
    latticeKernel (cubeFrequencies d N) u v =
      ((∏ j, Real.sin ((2 * N + 1) * π * (u j - v j)) / Real.sin (π * (u j - v j)) : ℝ) : ℂ) := by
  sorry

/-- The points `λ ∈ ℤ^d` with `λ_1² + ⋯ + λ_d² = N`; their number is `r_d(N)`. -/
@[expose] def sphereFrequencies (d N : ℕ) : Finset (Fin d → ℤ) :=
  (Finset.Icc (fun _ ↦ -(N : ℤ)) fun _ ↦ (N : ℤ)).filter fun n ↦ ∑ i, n i ^ 2 = N

/-- The bound for the coordinates in the definition of `sphereFrequencies` is not a restriction. -/
theorem mem_sphereFrequencies {N : ℕ} {n : Fin d → ℤ} :
    n ∈ sphereFrequencies d N ↔ ∑ i, n i ^ 2 = N := by
  sorry

/-- `r_2(4) = 4`. -/
theorem card_sphereFrequencies_two_four : (sphereFrequencies 2 4).card = 4 := by
  sorry

/-- The characters `e^{2πi⟨u, λ⟩}`, `λ ∈ ℤ^d`, `|λ|² = N`, span the space of the `ℤ^d`-periodic
eigenfunctions of the Laplacian of eigenvalue `-4π² N`. -/
theorem mem_span_exp_iff {N : ℕ} {f : Euc d → ℂ} :
    f ∈ Submodule.span ℂ ((fun (n : Fin d → ℤ) (u : Euc d) ↦
        Complex.exp (2 * π * Complex.I * (inner ℝ u (intVec n) : ℝ))) '' sphereFrequencies d N) ↔
      ContDiff ℝ 2 f ∧ (∀ v ∈ latticeOf (stdBasis d), ∀ x, f (x + v) = f x) ∧
        ∀ x, Laplacian.laplacian f x = -(4 * π ^ 2 * N) * f x := by
  sorry

/-- The characters `e^{2πi⟨u, λ⟩}`, `λ ∈ ℤ^d`, are linearly independent. -/
theorem linearIndependent_exp (d : ℕ) :
    LinearIndependent ℂ fun (n : Fin d → ℤ) (u : Euc d) ↦
      Complex.exp (2 * π * Complex.I * (inner ℝ u (intVec n) : ℝ)) := by
  sorry

/-- The eigenspace of eigenvalue `-4π² N` has dimension `r_d(N)`. -/
theorem finrank_span_exp (d N : ℕ) :
    Module.finrank ℂ (Submodule.span ℂ ((fun (n : Fin d → ℤ) (u : Euc d) ↦
        Complex.exp (2 * π * Complex.I * (inner ℝ u (intVec n) : ℝ))) '' sphereFrequencies d N)) =
      (sphereFrequencies d N).card := by
  sorry

end PeriodicRiesz
