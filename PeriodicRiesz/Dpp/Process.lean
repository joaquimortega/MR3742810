/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Dpp.Projection
public import TauCeti.Probability.Determinantal.LinearStatistic

/-!
# The determinantal process of a projection kernel

Section 1.2 and Proposition 1 of the paper: the measure `dppMeasure μ K n` is a probability, its
points are different, its joint intensities are `det (K(x_i, x_j))`, and the expectation of
`∑_{i ≠ j} f(x_i, x_j)` is the integral of `f` against `K(x, x) K(y, y) - |K(x, y)|²`. The theory of
finite determinantal ensembles is in Tau Ceti.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace PeriodicRiesz

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ] {n : ℕ} {K : X → X → ℂ}

/-- The second joint intensity `ρ₂(x, y) = K(x, x) K(y, y) - |K(x, y)|²`. -/
@[expose] noncomputable def intensityTwo (K : X → X → ℂ) (p : X × X) : ℝ :=
  (K p.1 p.1).re * (K p.2 p.2).re - ‖K p.1 p.2‖ ^ 2

/-- The process with a projection kernel of trace `n` is well defined: the density
`det (K(x_i, x_j)) / n!` has integral `1`. -/
theorem isProbabilityMeasure_dppMeasure (hK : IsProjectionKernel μ K) (hn : HasTrace μ K n) :
    IsProbabilityMeasure (dppMeasure μ K n) := by
  sorry

/-- Almost surely the `n` points of the process are different: the process is simple and has `n`
points. -/
theorem ae_injective_dppMeasure (hK : IsProjectionKernel μ K) (hn : HasTrace μ K n) :
    ∀ᵐ x ∂dppMeasure μ K n, Function.Injective x := by
  sorry

/-- The joint intensities of the process are `ρ_k = det (K(x_i, x_j))`: for disjoint sets
`D_1, …, D_k`, `𝔼[𝒳(D_1) ⋯ 𝒳(D_k)] = ∫_{D_1 × ⋯ × D_k} det (K(x_i, x_j)) dμ ⋯ dμ`. -/
theorem lintegral_prod_card_dppMeasure (hK : IsProjectionKernel μ K) (hn : HasTrace μ K n) {k : ℕ}
    {D : Fin k → Set X} (hD : ∀ i, MeasurableSet (D i))
    (hdisj : Pairwise fun i j ↦ Disjoint (D i) (D j)) :
    ∫⁻ x, ∏ i, (Nat.card {j // x j ∈ D i} : ℝ≥0∞) ∂dppMeasure μ K n =
      ∫⁻ y in univ.pi D, ENNReal.ofReal (Matrix.of fun i j ↦ K (y i) (y j)).det.re
        ∂Measure.pi fun _ ↦ μ := by
  sorry

/-- **Proposition 1.** For a measurable `f ≥ 0`,
`𝔼 ∑_{i ≠ j} f(x_i, x_j) = ∫∫ (K(x, x) K(y, y) - |K(x, y)|²) f(x, y) dμ(x) dμ(y)`. -/
theorem proposition1 (hK : IsProjectionKernel μ K) (hn : HasTrace μ K n) {f : X × X → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, ∑ i, ∑ j with j ≠ i, f (x i, x j) ∂dppMeasure μ K n =
      ∫⁻ p, ENNReal.ofReal (intensityTwo K p) * f p ∂μ.prod μ := by
  sorry

/-- **Proposition 1** for functions `f` that change sign, if `f` is integrable for the second joint
intensity. This is the form that is used for the energy. -/
theorem proposition1_real (hK : IsProjectionKernel μ K) (hn : HasTrace μ K n) {f : X × X → ℝ}
    (hf : Integrable (fun p ↦ intensityTwo K p * f p) (μ.prod μ)) :
    Integrable (fun x ↦ ∑ i, ∑ j with j ≠ i, f (x i, x j)) (dppMeasure μ K n) ∧
      ∫ x, ∑ i, ∑ j with j ≠ i, f (x i, x j) ∂dppMeasure μ K n =
        ∫ p, intensityTwo K p * f p ∂μ.prod μ := by
  sorry

end PeriodicRiesz
