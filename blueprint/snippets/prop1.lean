import PeriodicRiesz
open MeasureTheory PeriodicRiesz TauCeti
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ] {n : ℕ}
-- does proposition1_real follow literally from Tau Ceti for a finite rank kernel?
example {φ : Fin n → X → ℂ} (hφ : ∀ i, MemLp (φ i) 2 μ)
    (ho : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0) {f : X × X → ℝ}
    (hf : Integrable (fun p ↦ intensityTwo (finiteRankKernel φ) p * f p) (μ.prod μ)) :
    ∫ x, ∑ a : Fin 2 ↪ Fin n, f (x (a 0), x (a 1)) ∂determinantalEnsemble μ φ =
        ∫ p, intensityTwo (finiteRankKernel φ) p * f p ∂μ.prod μ := by
  have hF : Integrable (fun y : Fin 2 → X ↦
      RCLike.re ((Matrix.of (finiteRankKernel φ)).submatrix y y).det • f (y 0, y 1))
        (Measure.pi fun _ ↦ μ) := by
    refine (((measurePreserving_piFinTwo fun _ : Fin 2 ↦ μ).integrable_comp_emb
      (MeasurableEquiv.measurableEmbedding _)).2 hf).congr (.of_forall fun y ↦ ?_)
    have := re_det_submatrix_finiteRankKernel_fin_two φ y
    simp only [smul_eq_mul, Function.comp_apply, this]; rfl
  have h := integral_sum_embedding_comp_determinantalEnsemble hφ ho hF
  refine h.trans ?_
  rw [← (measurePreserving_piFinTwo fun _ : Fin 2 ↦ μ).integral_comp
    (MeasurableEquiv.measurableEmbedding _)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [re_det_submatrix_finiteRankKernel_fin_two]; rfl
