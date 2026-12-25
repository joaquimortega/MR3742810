/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Definitions for "Expected Riesz energy of some determinantal processes on flat tori"

J. Marzo, J. Ortega-Cerdà, *Expected Riesz energy of some determinantal processes on flat tori*,
Constr. Approx. 47 (2018), 75–88.

A lattice `Λ = A ℤ^d` of `ℝ^d` is a `Submodule ℤ (Euc d)`. When a fundamental domain is needed, the
lattice is given by the basis `b` of the columns of `A`: the lattice is `span ℤ (range b)`, the
domain `Ω` is `ZSpan.fundamentalDomain b`, and the covolume `|Λ| = |det A|` is
`ZLattice.covolume Λ`. A point process with `n` points is given by the law of a random vector
`(x₁, …, x_n)`: `dppMeasure μ K n` has the density `det (K(x_i, x_j)) / n!` with respect to `μ^n`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Asymptotics
open scoped ENNReal Topology Real

namespace PeriodicRiesz

/-- The Euclidean space `ℝ^d`. -/
abbrev Euc (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-! ### Lattices and tori -/

/-- The lattice `Λ = A ℤ^d` spanned by the basis `b`, the columns of the matrix `A`. -/
abbrev latticeOf (b : Basis (Fin d) ℝ (Euc d)) : Submodule ℤ (Euc d) :=
  Submodule.span ℤ (range b)

/-- The normalized Lebesgue measure `μ` on the fundamental domain
`Ω = {t₁ v₁ + ⋯ + t_d v_d : 0 ≤ t_i < 1}` of the lattice with basis `b`. -/
def torusMeasure (b : Basis (Fin d) ℝ (Euc d)) : Measure (Euc d) :=
  (volume (ZSpan.fundamentalDomain b))⁻¹ • volume.restrict (ZSpan.fundamentalDomain b)

/-- The dual lattice `Λ^* = {x | ⟨x, v⟩ ∈ ℤ for all v ∈ Λ}`. -/
def dualLattice (Λ : Submodule ℤ (Euc d)) : Submodule ℤ (Euc d) where
  carrier := {x | ∀ v ∈ Λ, ∃ n : ℤ, inner ℝ x v = n}
  zero_mem' v _ := ⟨0, by simp⟩
  add_mem' {x y} hx hy v hv := by
    obtain ⟨m, hm⟩ := hx v hv
    obtain ⟨n, hn⟩ := hy v hv
    exact ⟨m + n, by simp [inner_add_left, hm, hn]⟩
  smul_mem' c x hx v hv := by
    obtain ⟨m, hm⟩ := hx v hv
    exact ⟨c * m, by rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, hm]; simp⟩

/-! ### The periodic Riesz potential and the energies -/

/-- The Epstein–Hurwitz zeta function `ζ_Λ(s; x) = ∑_{v ∈ Λ} |x + v|^{-s}`, for `Re s > d`. -/
def epsteinHurwitz (Λ : Submodule ℤ (Euc d)) (s : ℂ) (x : Euc d) : ℂ :=
  ∑' v : Λ, ((‖x + v‖ : ℝ) : ℂ) ^ (-s)

/-- The first integral in (1), `∫_1^∞ e^{-r² t} t^{s/2-1} / Γ(s/2) dt`, with `r = |x + v|`. -/
def nearTerm (s : ℂ) (r : ℝ) : ℂ :=
  ∫ t in Ioi (1 : ℝ), (Real.exp (-(r ^ 2 * t)) : ℂ) *
    ((t : ℂ) ^ (s / 2 - 1) / Complex.Gamma (s / 2))

/-- The second integral in (1), `∫_0^1 (π/t)^{d/2} e^{-π² r² / t} t^{s/2-1} / Γ(s/2) dt`, with
`r = |w|`. -/
def farTerm (d : ℕ) (s : ℂ) (r : ℝ) : ℂ :=
  ∫ t in Ioc (0 : ℝ) 1, (((π / t) ^ ((d : ℝ) / 2) * Real.exp (-(π ^ 2 * r ^ 2 / t)) : ℝ) : ℂ) *
    ((t : ℂ) ^ (s / 2 - 1) / Complex.Gamma (s / 2))

/-- The function `F_{s,Λ}(x)` of formula (1). -/
def periodicRiesz (Λ : Submodule ℤ (Euc d)) (s : ℂ) (x : Euc d) : ℂ :=
  ∑' v : Λ, nearTerm s ‖x + v‖ + ((ZLattice.covolume Λ : ℝ) : ℂ)⁻¹ *
    ∑' w : {w : dualLattice Λ // w ≠ 0},
      Complex.exp (2 * π * Complex.I * (inner ℝ x (w : Euc d) : ℝ)) * farTerm d s ‖(w : Euc d)‖

/-- The periodic Riesz `s`-energy `E_{s,Λ}(ω) = ∑_{k ≠ j} F_{s,Λ}(x_k - x_j)`. The values of `F` are
real for real `s`, see `PeriodicRiesz.periodicRiesz_im`. -/
def energy {n : ℕ} (Λ : Submodule ℤ (Euc d)) (s : ℝ) (ω : Fin n → Euc d) : ℝ :=
  ∑ k, ∑ j with j ≠ k, (periodicRiesz Λ s (ω k - ω j)).re

/-- The minimal periodic Riesz `s`-energy `ℰ_{s,Λ}(n)`. The infimum is over the configurations of
`n` points that are different modulo `Λ`; for the others the energy is `+∞`. -/
def minEnergy (Λ : Submodule ℤ (Euc d)) (s : ℝ) (n : ℕ) : ℝ :=
  ⨅ ω : {ω : Fin n → Euc d // ∀ i j, i ≠ j → ω i - ω j ∉ Λ}, energy Λ s ω.val

/-- The constant `2 π^{d/2} |Λ|⁻¹ / (Γ(s/2) (d - s))`, the mean of `F_{s,Λ}`. -/
def meanConst (Λ : Submodule ℤ (Euc d)) (s : ℝ) : ℝ :=
  2 * π ^ ((d : ℝ) / 2) * (ZLattice.covolume Λ)⁻¹ / (Real.Gamma (s / 2) * (d - s))

/-- The constant `π^{s-d/2} Γ((d-s)/2) / Γ(s/2)` in the Fourier transform of `|x|^{-s}`. -/
def fourierConst (d : ℕ) (s : ℝ) : ℝ :=
  π ^ (s - (d : ℝ) / 2) * Real.Gamma ((d - s) / 2) / Real.Gamma (s / 2)

/-- The analytic continuation of the Epstein zeta function `ζ_Λ(s) = ∑_{v ∈ Λ \ {0}} |v|^{-s}`,
written as in (1). -/
def epsteinZeta (Λ : Submodule ℤ (Euc d)) (s : ℂ) : ℂ :=
  ∑' v : {v : Λ // v ≠ 0}, nearTerm s ‖(v : Euc d)‖ +
    ((ZLattice.covolume Λ : ℝ) : ℂ)⁻¹ *
      ∑' w : {w : dualLattice Λ // w ≠ 0}, farTerm d s ‖(w : Euc d)‖ -
    (Complex.Gamma (s / 2 + 1))⁻¹ -
    2 * (π : ℂ) ^ ((d : ℂ) / 2) * ((ZLattice.covolume Λ : ℝ) : ℂ)⁻¹ /
      (Complex.Gamma (s / 2) * (d - s))

/-! ### Determinantal point processes -/

section Dpp

variable {X : Type*} [MeasurableSpace X]

/-- **Definition 1.** `K` is a projection kernel for the measure `μ`: it is Hermitian and the
integral operator with kernel `K` is a projection. All the identities hold at every point, because
the density of the process uses the values of `K` on the diagonal. -/
structure IsProjectionKernel (μ : Measure X) (K : X → X → ℂ) : Prop where
  /-- The kernel is measurable. -/
  measurable : Measurable (Function.uncurry K)
  /-- The functions `K(x, ·)` are square integrable. -/
  memLp (x : X) : MemLp (K x) 2 μ
  /-- The kernel is Hermitian. -/
  conj_apply (x y : X) : (starRingEnd ℂ) (K x y) = K y x
  /-- The operator is idempotent: `∫ K(x, z) K(z, y) dμ(z) = K(x, y)`. -/
  integral_mul (x y : X) : ∫ z, K x z * K z y ∂μ = K x y

/-- The trace of the kernel `K` is `n`: `∫ K(x, x) dμ(x) = n`. -/
def HasTrace (μ : Measure X) (K : X → X → ℂ) (n : ℕ) : Prop :=
  Integrable (fun x ↦ K x x) μ ∧ ∫ x, K x x ∂μ = n

/-- The law of the random vector `(x₁, …, x_n)` with density `det (K(x_i, x_j)) / n!`, the
determinantal process with kernel `K`. -/
def dppMeasure (μ : Measure X) (K : X → X → ℂ) (n : ℕ) : Measure (Fin n → X) :=
  (Measure.pi fun _ ↦ μ).withDensity fun x ↦
    ENNReal.ofReal ((Matrix.of fun i j ↦ K (x i) (x j)).det.re / n.factorial)

end Dpp

/-- The kernel `K(u, v) = ∑_{w ∈ κ} e^{2πi⟨u - v, w⟩}`. The finite set `κ` of frequencies is the
support of the function `κ_N : Λ^* → {0, 1}` of the paper. -/
def latticeKernel (κ : Finset (Euc d)) (u v : Euc d) : ℂ :=
  ∑ w ∈ κ, Complex.exp (2 * π * Complex.I * (inner ℝ (u - v) w : ℝ))

/-! ### The continuous energy and the constants -/

/-- The multiple `ν` of the Lebesgue measure for which a fundamental domain of `Λ^*` has measure
`1`. -/
def dualMeasure (Λ : Submodule ℤ (Euc d)) : Measure (Euc d) :=
  ENNReal.ofReal (ZLattice.covolume Λ) • volume

/-- The energy `I_ν^D(t) = ∫_{D × D} |x - y|^{-t} dν(x) dν(y)`. -/
def contEnergy (ν : Measure (Euc d)) (D : Set (Euc d)) (t : ℝ) : ℝ :=
  ∫ x in D, ∫ y in D, ‖x - y‖ ^ (-t) ∂ν ∂ν

/-- The symmetric decreasing rearrangement `f^*(x) = sup {t | |B(0, |x|)| < |{f > t}|}` of a
function `f ≥ 0`: a radial nonincreasing function whose superlevel sets have the measure of those
of `f`. It is `TauCeti.schwarzRearrangement` for the Lebesgue measure, see
`rearrangement_eq_schwarzRearrangement`. -/
def rearrangement (f : Euc d → ℝ≥0∞) (x : Euc d) : ℝ≥0∞ :=
  ⨆ (t : ℝ≥0∞) (_ : volume (ball (0 : Euc d) ‖x‖) < volume {y | t < f y}), t

/-- The area `ω_{d-1} = d π^{d/2} / Γ(d/2 + 1)` of the unit sphere of `ℝ^d`. -/
def sphereArea (d : ℕ) : ℝ := d * (π ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1))

/-- The Bessel function `J_ν(t)` for real `ν` and `t > 0`, with real values. -/
def realBesselJ (ν t : ℝ) : ℝ := (Complex.besselJ ν t).re

/-- The constant `A_{s,d}` of Remark 2. -/
def constA (d : ℕ) (s : ℝ) : ℝ :=
  -(d * (2 * π * (d / sphereArea d) ^ (1 / (d : ℝ))) ^ s *
    (Real.Gamma ((d - s) / 2) * Real.Gamma (d + 1) * Real.Gamma ((s + 1) / 2) /
      (2 ^ (d + 1) * Real.Gamma ((d : ℝ) / 2 + 1) * Real.Gamma (s / 2 + 1) *
        Real.Gamma ((d + s) / 2 + 1) * Real.Gamma (((d : ℝ) + 1) / 2))))

/-- The asymptotic formula (2) for the minimal energy, with the constant `C = C_{s,d}`. -/
def HasSecondOrderTerm (Λ : Submodule ℤ (Euc d)) (s C : ℝ) : Prop :=
  (fun n : ℕ ↦ minEnergy Λ s n - (meanConst Λ s * (n : ℝ) ^ 2 +
    C * ZLattice.covolume Λ ^ (-(s / d)) * (n : ℝ) ^ (1 + s / d))) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 + s / d)

/-- The constant `C_{s,d}` of the asymptotic formula (2). It is defined with the lattice `ℤ^d`:
`C_{s,d} = lim (ℰ_{s,ℤ^d}(n) - c n²) / n^{1+s/d}`, where `c` is `meanConst`. The limit exists and
the constant is the same for all lattices, see `PeriodicRiesz.hasSecondOrderTerm`. -/
def secondOrderConst (d : ℕ) (s : ℝ) : ℝ :=
  limUnder atTop fun n : ℕ ↦
    (minEnergy (latticeOf (EuclideanSpace.basisFun (Fin d) ℝ).toBasis) s n -
      meanConst (latticeOf (EuclideanSpace.basisFun (Fin d) ℝ).toBasis) s * (n : ℝ) ^ 2) /
        (n : ℝ) ^ (1 + s / d)

end PeriodicRiesz
