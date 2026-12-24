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

Section 1.2 and Proposition 1 of J. Marzo, J. Ortega-Cerdà, *Expected Riesz energy of some
determinantal processes on flat tori*: the measure `dppMeasure μ K n` is a probability, its
points are different, its joint intensities are `det (K(x_i, x_j))`, and the expectation of
`∑_{i ≠ j} f(x_i, x_j)` is the integral of `f` against `K(x, x) K(y, y) - |K(x, y)|²`. The theory of
finite determinantal ensembles is in Tau Ceti.

## Implementation notes

`IsProjectionKernel.exists_orthonormal` writes `K` as the Gram kernel `TauCeti.finiteRankKernel φ`,
so that `dppMeasure μ K n` is `TauCeti.determinantalEnsemble μ φ`; all the statements are
transported from the ensemble.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
open TauCeti

namespace PeriodicRiesz

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ] {n : ℕ} {K : X → X → ℂ}

/-- The second joint intensity `ρ₂(x, y) = K(x, x) K(y, y) - |K(x, y)|²`. -/
@[expose] noncomputable def intensityTwo (K : X → X → ℂ) (p : X × X) : ℝ :=
  (K p.1 p.1).re * (K p.2 p.2).re - ‖K p.1 p.2‖ ^ 2

omit [SigmaFinite μ] in
private theorem dppMeasure_eq_determinantalEnsemble (φ : Fin n → X → ℂ) :
    dppMeasure μ (finiteRankKernel φ) n = determinantalEnsemble μ φ := by
  rw [determinantalEnsemble_def, dppMeasure]
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  simp only [determinantalDensity_eq_re_det_finiteRankKernel_div_factorial, Fintype.card_fin,
    RCLike.re_to_complex]

omit [SigmaFinite μ] in
/-- A projection kernel with trace `n` is the Gram kernel of an orthonormal system. -/
private theorem exists_finiteRankKernel (hK : IsProjectionKernel μ K) (hn : HasTrace μ K n) :
    ∃ φ : Fin n → X → ℂ, (∀ i, MemLp (φ i) 2 μ) ∧
      (∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0) ∧ K = finiteRankKernel φ := by
  obtain ⟨φ, -, hφ, ho, h⟩ := hK.exists_orthonormal hn
  refine ⟨φ, hφ, ho, ?_⟩
  ext x y
  rw [finiteRankKernel_def, h]

/-- The sum over the ordered pairs of different indices is the sum over `Fin 2 ↪ Fin n`. -/
private theorem sum_sum_ne_eq_sum_embedding {M : Type*} [AddCommMonoid M]
    (g : Fin n → Fin n → M) :
    ∑ i, ∑ j with j ≠ i, g i j = ∑ a : Fin 2 ↪ Fin n, g (a 0) (a 1) := by
  rw [Fintype.sum_equiv Function.Embedding.twoEmbeddingEquiv (fun a ↦ g (a 0) (a 1))
      (fun p ↦ g p.val.1 p.val.2) fun _ ↦ rfl,
    ← Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2) (by simp)
      (fun p ↦ g p.1 p.2), Finset.sum_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [Finset.sum_filter, ne_comm]

/-- The process with a projection kernel of trace `n` is well defined: the density
`det (K(x_i, x_j)) / n!` has integral `1`. -/
theorem isProbabilityMeasure_dppMeasure (hK : IsProjectionKernel μ K) (hn : HasTrace μ K n) :
    IsProbabilityMeasure (dppMeasure μ K n) := by
  obtain ⟨φ, hφ, ho, rfl⟩ := exists_finiteRankKernel hK hn
  rw [dppMeasure_eq_determinantalEnsemble]
  exact isProbabilityMeasure_determinantalEnsemble hφ ho

/-- Almost surely the `n` points of the process are different: the process is simple and has `n`
points. -/
theorem ae_injective_dppMeasure (hK : IsProjectionKernel μ K) (hn : HasTrace μ K n) :
    ∀ᵐ x ∂dppMeasure μ K n, Function.Injective x := by
  obtain ⟨φ, hφ, -, rfl⟩ := exists_finiteRankKernel hK hn
  rw [dppMeasure_eq_determinantalEnsemble]
  exact ae_injective_determinantalEnsemble fun i ↦ (hφ i).aestronglyMeasurable.aemeasurable

/-- The joint intensities of the process are `ρ_k = det (K(x_i, x_j))`: for disjoint sets
`D_1, …, D_k`, `𝔼[𝒳(D_1) ⋯ 𝒳(D_k)] = ∫_{D_1 × ⋯ × D_k} det (K(x_i, x_j)) dμ ⋯ dμ`. -/
theorem lintegral_prod_card_dppMeasure (hK : IsProjectionKernel μ K) (hn : HasTrace μ K n) {k : ℕ}
    {D : Fin k → Set X} (hD : ∀ i, MeasurableSet (D i))
    (hdisj : Pairwise fun i j ↦ Disjoint (D i) (D j)) :
    ∫⁻ x, ∏ i, (Nat.card {j // x j ∈ D i} : ℝ≥0∞) ∂dppMeasure μ K n =
      ∫⁻ y in univ.pi D, ENNReal.ofReal (Matrix.of fun i j ↦ K (y i) (y j)).det.re
        ∂Measure.pi fun _ ↦ μ := by
  classical
  obtain ⟨φ, hφ, ho, rfl⟩ := exists_finiteRankKernel hK hn
  rw [dppMeasure_eq_determinantalEnsemble]
  set f : (Fin k → X) → ℝ≥0∞ := (univ.pi D).indicator 1 with hf_def
  have hf : Measurable f := measurable_one.indicator (.univ_pi hD)
  have hcount (x : Fin n → X) :
      ∏ i, (Nat.card {j // x j ∈ D i} : ℝ≥0∞) = ∑ a : Fin k ↪ Fin n, f (x ∘ a) := by
    have h1 (i : Fin k) :
        (Nat.card {j // x j ∈ D i} : ℝ≥0∞) = ∑ j, (D i).indicator 1 (x j) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.natCast_card_filter]
      simp only [indicator_apply, Pi.one_apply]
    have h2 (a : Fin k → Fin n) : ∏ i, (D i).indicator (1 : X → ℝ≥0∞) (x (a i)) = f (x ∘ a) := by
      by_cases h : x ∘ a ∈ univ.pi D
      · rw [hf_def, indicator_of_mem h]
        exact Finset.prod_eq_one fun i _ ↦ by
          rw [indicator_of_mem (show x (a i) ∈ D i from h i (mem_univ i)), Pi.one_apply]
      · rw [hf_def, indicator_of_notMem h]
        obtain ⟨i, hi⟩ : ∃ i, x (a i) ∉ D i := by simpa [mem_univ_pi] using h
        exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)
    have h3 (a : Fin k → Fin n) (ha : ¬ Function.Injective a) : f (x ∘ a) = 0 := by
      refine indicator_of_notMem (fun h ↦ ha fun i j hij ↦ ?_) _
      by_contra hne
      have hi : x (a i) ∈ D i := h i (mem_univ i)
      have hj : x (a j) ∈ D j := h j (mem_univ j)
      rw [← hij] at hj
      exact disjoint_left.1 (hdisj hne) hi hj
    simp_rw [h1]
    rw [Fintype.prod_sum]
    simp_rw [h2]
    rw [← Finset.sum_filter_of_ne (p := Function.Injective) fun a _ ha ↦
      not_imp_comm.1 (h3 a) ha]
    rw [Finset.sum_subtype (p := Function.Injective) _ (fun a ↦ by simp)]
    exact Fintype.sum_equiv (Equiv.subtypeInjectiveEquivEmbedding _ _) _ _ fun _ ↦ rfl
  simp_rw [hcount]
  rw [lintegral_sum_embedding_comp_determinantalEnsemble hφ ho hf,
    ← lintegral_indicator (.univ_pi hD)]
  refine lintegral_congr fun y ↦ ?_
  by_cases h : y ∈ univ.pi D
  · rw [hf_def, indicator_of_mem h, indicator_of_mem h, Pi.one_apply, one_mul]
    rfl
  · rw [hf_def, indicator_of_notMem h, indicator_of_notMem h, zero_mul]

/-- **Proposition 1.** For a measurable `f ≥ 0`,
`𝔼 ∑_{i ≠ j} f(x_i, x_j) = ∫∫ (K(x, x) K(y, y) - |K(x, y)|²) f(x, y) dμ(x) dμ(y)`. -/
theorem proposition1 (hK : IsProjectionKernel μ K) (hn : HasTrace μ K n) {f : X × X → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, ∑ i, ∑ j with j ≠ i, f (x i, x j) ∂dppMeasure μ K n =
      ∫⁻ p, ENNReal.ofReal (intensityTwo K p) * f p ∂μ.prod μ := by
  obtain ⟨φ, hφ, ho, rfl⟩ := exists_finiteRankKernel hK hn
  rw [dppMeasure_eq_determinantalEnsemble]
  have hg : Measurable fun y : Fin 2 → X ↦ f (y 0, y 1) :=
    hf.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
  simp_rw [sum_sum_ne_eq_sum_embedding]
  refine (lintegral_sum_embedding_comp_determinantalEnsemble hφ ho hg).trans ?_
  rw [← (measurePreserving_piFinTwo fun _ : Fin 2 ↦ μ).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _)]
  refine lintegral_congr fun y ↦ ?_
  rw [re_det_submatrix_finiteRankKernel_fin_two, mul_comm]
  rfl

/-- **Proposition 1** for functions `f` that change sign, if `f` is integrable for the second joint
intensity. This is the form that is used for the energy. -/
theorem proposition1_real (hK : IsProjectionKernel μ K) (hn : HasTrace μ K n) {f : X × X → ℝ}
    (hf : Integrable (fun p ↦ intensityTwo K p * f p) (μ.prod μ)) :
    Integrable (fun x ↦ ∑ i, ∑ j with j ≠ i, f (x i, x j)) (dppMeasure μ K n) ∧
      ∫ x, ∑ i, ∑ j with j ≠ i, f (x i, x j) ∂dppMeasure μ K n =
        ∫ p, intensityTwo K p * f p ∂μ.prod μ := by
  obtain ⟨φ, hφ, ho, rfl⟩ := exists_finiteRankKernel hK hn
  rw [dppMeasure_eq_determinantalEnsemble]
  have hF : Integrable (fun y : Fin 2 → X ↦
      RCLike.re ((Matrix.of (finiteRankKernel φ)).submatrix y y).det • f (y 0, y 1))
        (Measure.pi fun _ ↦ μ) := by
    refine (((measurePreserving_piFinTwo fun _ : Fin 2 ↦ μ).integrable_comp_emb
      (MeasurableEquiv.measurableEmbedding _)).2 hf).congr (.of_forall fun y ↦ ?_)
    have := re_det_submatrix_finiteRankKernel_fin_two φ y
    simp only [smul_eq_mul, Function.comp_apply, this]
    rfl
  simp_rw [sum_sum_ne_eq_sum_embedding]
  refine ⟨integrable_finsetSum _ fun a _ ↦
    integrable_comp_determinantalEnsemble hφ ho hF a, ?_⟩
  refine (integral_sum_embedding_comp_determinantalEnsemble hφ ho hF).trans ?_
  rw [← (measurePreserving_piFinTwo fun _ : Fin 2 ↦ μ).integral_comp
    (MeasurableEquiv.measurableEmbedding _)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [re_det_submatrix_finiteRankKernel_fin_two]
  rfl

end PeriodicRiesz
