/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Defs
public import TauCeti.Algebra.Module.ZLattice.Dual
public import TauCeti.Algebra.Module.ZLattice.Covolume

/-!
# Lattices, dual lattices and characters

Section 1.2.1 of the paper: the normalized measure of the torus, and the orthonormality of the
characters `e^{2πi⟨u, w⟩}`, `w ∈ Λ^*`.

## Main results

* `dualLattice_eq_dual`, and `tsum_dualLattice`, `tsum_dualLattice_ne_zero`,
  `summable_dualLattice_iff`, `summable_dualLattice_ne_zero_iff` to pass from sums over
  `dualLattice Λ` to sums over `ZLattice.dual Λ`.

## Implementation notes

The lemma `isProjectionKernel_latticeKernel` is proved directly from the orthonormality of the
characters, so that this file does not depend on the determinantal processes.
-/

public section

open MeasureTheory Metric Set Filter Module Topology
open scoped ENNReal Real

namespace PeriodicRiesz

variable {d : ℕ}

/-- The dual lattice is the one of Tau Ceti. -/
theorem dualLattice_eq_dual (Λ : Submodule ℤ (Euc d)) : dualLattice Λ = ZLattice.dual Λ := by
  ext x
  rw [ZLattice.mem_dual]
  rfl

instance (Λ : Submodule ℤ (Euc d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    DiscreteTopology (dualLattice Λ) := by
  rw [dualLattice_eq_dual]
  infer_instance

instance (Λ : Submodule ℤ (Euc d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    IsZLattice ℝ (dualLattice Λ) := by
  simp only [dualLattice_eq_dual]
  infer_instance

/-- `|Λ^*| = |Λ|⁻¹`. -/
theorem covolume_dualLattice (Λ : Submodule ℤ (Euc d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ZLattice.covolume (dualLattice Λ) = (ZLattice.covolume Λ)⁻¹ := by
  simp only [dualLattice_eq_dual]
  exact ZLattice.covolume_dual Λ

/-- The nonzero points of `dualLattice Λ` are those of `ZLattice.dual Λ`. -/
@[expose] noncomputable def dualLatticeNeZeroEquiv (Λ : Submodule ℤ (Euc d)) :
    {w : dualLattice Λ // w ≠ 0} ≃ {w : ZLattice.dual Λ // w ≠ 0} :=
  (LinearEquiv.ofEq _ _ (dualLattice_eq_dual Λ)).toEquiv.subtypeEquiv fun w ↦ by simp

/-- A sum over `dualLattice Λ` is a sum over `ZLattice.dual Λ`. -/
theorem tsum_dualLattice {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (Λ : Submodule ℤ (Euc d)) (f : Euc d → α) :
    ∑' w : dualLattice Λ, f w = ∑' w : ZLattice.dual Λ, f w :=
  (LinearEquiv.ofEq _ _ (dualLattice_eq_dual Λ)).toEquiv.tsum_eq
    fun w : ZLattice.dual Λ ↦ f w

/-- A sum over `dualLattice Λ \ {0}` is a sum over `ZLattice.dual Λ \ {0}`. -/
theorem tsum_dualLattice_ne_zero {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (Λ : Submodule ℤ (Euc d)) (f : Euc d → α) :
    ∑' w : {w : dualLattice Λ // w ≠ 0}, f (w : Euc d) =
      ∑' w : {w : ZLattice.dual Λ // w ≠ 0}, f (w : Euc d) :=
  (dualLatticeNeZeroEquiv Λ).tsum_eq fun w : {w : ZLattice.dual Λ // w ≠ 0} ↦ f (w : Euc d)

/-- Summability over `dualLattice Λ` is summability over `ZLattice.dual Λ`. -/
theorem summable_dualLattice_iff {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (Λ : Submodule ℤ (Euc d)) (f : Euc d → α) :
    (Summable fun w : dualLattice Λ ↦ f w) ↔ Summable fun w : ZLattice.dual Λ ↦ f w :=
  (LinearEquiv.ofEq _ _ (dualLattice_eq_dual Λ)).toEquiv.summable_iff
    (f := fun w : ZLattice.dual Λ ↦ f w)

/-- Summability over `dualLattice Λ \ {0}` is summability over `ZLattice.dual Λ \ {0}`. -/
theorem summable_dualLattice_ne_zero_iff {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (Λ : Submodule ℤ (Euc d)) (f : Euc d → α) :
    (Summable fun w : {w : dualLattice Λ // w ≠ 0} ↦ f (w : Euc d)) ↔
      Summable fun w : {w : ZLattice.dual Λ // w ≠ 0} ↦ f (w : Euc d) :=
  (dualLatticeNeZeroEquiv Λ).summable_iff
    (f := fun w : {w : ZLattice.dual Λ // w ≠ 0} ↦ f (w : Euc d))

variable (b : Basis (Fin d) ℝ (Euc d))

/-- `Λ^* = (A^t)⁻¹ ℤ^d`, where the columns of `A` are the vectors of the basis. -/
theorem mem_dualLattice_latticeOf {x : Euc d} :
    x ∈ dualLattice (latticeOf b) ↔
      ∃ n : Fin d → ℤ, (Matrix.of fun i j ↦ b j i).transpose.mulVec x = fun i ↦ (n i : ℝ) := by
  have key : ∀ i, (Matrix.of fun i j ↦ b j i).transpose.mulVec x i = inner ℝ x (b i) := by
    intro i
    rw [PiLp.inner_apply]
    simp [Matrix.mulVec, dotProduct]
  constructor
  · intro hx
    choose n hn using fun i ↦ hx (b i) (Submodule.subset_span (mem_range_self i))
    exact ⟨n, funext fun i ↦ (key i).trans (hn i)⟩
  · rintro ⟨n, hn⟩ v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      exact ⟨n i, (key i).symm.trans (congrFun hn i)⟩
    | zero => exact ⟨0, by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨m, hm⟩ := hu
      obtain ⟨k, hk⟩ := hv
      exact ⟨m + k, by simp [inner_add_right, hm, hk]⟩
    | smul c v _ hv =>
      obtain ⟨m, hm⟩ := hv
      exact ⟨c * m, by rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hm]; simp⟩

/-- `|Λ| = |det A|`, where the columns of `A` are the vectors of the basis. -/
theorem covolume_latticeOf :
    ZLattice.covolume (latticeOf b) = |(Matrix.of fun i j ↦ b j i).det| := by
  set b₀ := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis with hb₀
  have h1 : volume.real (ZSpan.fundamentalDomain b₀) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped b₀ volume), measureReal_def,
      hb₀, OrthonormalBasis.coe_toBasis, OrthonormalBasis.volume_parallelepiped,
      ENNReal.toReal_one]
  have h2 : ((↑) : latticeOf b → Euc d) ∘ (b.restrictScalars ℤ) = b :=
    funext fun i ↦ b.restrictScalars_apply ℤ i
  rw [ZLattice.covolume_eq_det_mul_measureReal (latticeOf b) volume (b.restrictScalars ℤ) b₀, h1,
    mul_one, h2, Basis.det_apply]
  congr 2

instance : IsProbabilityMeasure (torusMeasure b) := by
  constructor
  rw [torusMeasure, _root_.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ZSpan.measure_fundamentalDomain_ne_zero b)
    (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne

/-- The integral over the torus is the integral over the fundamental domain divided by `|Λ|`. -/
theorem integral_torusMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Euc d → E) :
    ∫ u, f u ∂torusMeasure b =
      (ZLattice.covolume (latticeOf b))⁻¹ • ∫ u in ZSpan.fundamentalDomain b, f u := by
  rw [torusMeasure, integral_smul_measure, ENNReal.toReal_inv,
    ZLattice.covolume_eq_measure_fundamentalDomain (latticeOf b) volume
      (ZSpan.isAddFundamentalDomain b volume), measureReal_def]

/-- Integrability on the torus is integrability on the fundamental domain. -/
theorem integrable_torusMeasure_iff {E : Type*} [NormedAddCommGroup E] (f : Euc d → E) :
    Integrable f (torusMeasure b) ↔ IntegrableOn f (ZSpan.fundamentalDomain b) :=
  integrable_smul_measure
    (ENNReal.inv_ne_zero.2 (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne)
    (ENNReal.inv_ne_top.2 (ZSpan.measure_fundamentalDomain_ne_zero b))

/-- Unfolding: the integral over the torus of a periodization is the integral over `ℝ^d` divided by
`|Λ|`. -/
theorem integral_tsum_torusMeasure {f : Euc d → ℂ} (hf : Integrable f) :
    ∫ u, ∑' v : latticeOf b, f (u + v) ∂torusMeasure b =
      ((ZLattice.covolume (latticeOf b) : ℝ) : ℂ)⁻¹ * ∫ x, f x := by
  have h := ZSpan.isAddFundamentalDomain b (volume : Measure (Euc d))
  have hsum : ∫ x, f x = ∫ u in ZSpan.fundamentalDomain b, ∑' v : latticeOf b, f (u + v) := by
    have hm : ∀ v : latticeOf b, AEStronglyMeasurable (fun u ↦ f (u + v))
        (volume.restrict (ZSpan.fundamentalDomain b)) := fun v ↦
      (hf.comp_add_right (v : Euc d)).aestronglyMeasurable.restrict
    have hfin : ∑' v : latticeOf b, ∫⁻ u in ZSpan.fundamentalDomain b, ‖f (u + v)‖ₑ ≠ ∞ := by
      have := h.lintegral_eq_tsum'' fun x ↦ ‖f x‖ₑ
      simp only [Submodule.vadd_def, vadd_eq_add, add_comm (Subtype.val _)] at this
      rw [← this]
      exact hf.2.ne
    rw [integral_tsum hm hfin, h.integral_eq_tsum'' f hf]
    simp only [Submodule.vadd_def, vadd_eq_add, add_comm (Subtype.val _)]
  rw [integral_torusMeasure_eq, ← hsum, Complex.real_smul, Complex.ofReal_inv]

/-- The translates of a `Λ`-periodic integrable function are integrable on the torus. -/
theorem integrable_torusMeasure_add_right {E : Type*} [NormedAddCommGroup E] {f : Euc d → E}
    (hf : ∀ v ∈ latticeOf b, ∀ x, f (x + v) = f x) (hi : Integrable f (torusMeasure b))
    (a : Euc d) : Integrable (fun u ↦ f (u + a)) (torusMeasure b) := by
  have h := ZSpan.isAddFundamentalDomain b (volume : Measure (Euc d))
  have hper : ∀ (v : latticeOf b) x, f (v +ᵥ x) = f x := fun v x ↦ by
    rw [Submodule.vadd_def, vadd_eq_add, add_comm, hf v v.property]
  rw [integrable_torusMeasure_iff] at hi ⊢
  rw [h.integrableOn_iff (h.vadd_of_comm a) hper] at hi
  have := ((measurePreserving_add_left volume a).integrableOn_image
    (measurableEmbedding_addLeft a)).1 hi
  simpa only [Function.comp_def, add_comm a] using this

/-- The integral over the torus of a `Λ`-periodic function does not change with a translation. -/
theorem integral_torusMeasure_add_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Euc d → E} (hf : ∀ v ∈ latticeOf b, ∀ x, f (x + v) = f x) (a : Euc d) :
    ∫ u, f (u + a) ∂torusMeasure b = ∫ u, f u ∂torusMeasure b := by
  have h := ZSpan.isAddFundamentalDomain b (volume : Measure (Euc d))
  have hper : ∀ (v : latticeOf b) x, f (v +ᵥ x) = f x := fun v x ↦ by
    rw [Submodule.vadd_def, vadd_eq_add, add_comm, hf v v.property]
  rw [integral_torusMeasure_eq, integral_torusMeasure_eq,
    h.setIntegral_eq (h.vadd_of_comm a) hper]
  congr 1
  have := (measurePreserving_add_left volume a).setIntegral_image_emb
    (measurableEmbedding_addLeft a) f (ZSpan.fundamentalDomain b)
  simp only [add_comm a] at this
  rw [← this]
  simp only [← image_vadd, vadd_eq_add, add_comm a]

/-- The integral over the torus of a character is `0`, except for the trivial one. -/
theorem integral_exp_torusMeasure {w : Euc d} (hw : w ∈ dualLattice (latticeOf b)) :
    ∫ u, Complex.exp (2 * π * Complex.I * (inner ℝ u w : ℝ)) ∂torusMeasure b =
      if w = 0 then 1 else 0 := by
  split_ifs with h0
  · simp [h0]
  set f : Euc d → ℂ := fun u ↦ Complex.exp (2 * π * Complex.I * (inner ℝ u w : ℝ)) with hf
  set a : Euc d := (2 * ‖w‖ ^ 2)⁻¹ • w
  have ha : inner ℝ a w = (1 / 2 : ℝ) := by
    have : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 h0
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have hper : ∀ v ∈ latticeOf b, ∀ x, f (x + v) = f x := by
    intro v hv x
    obtain ⟨n, hn⟩ := hw v hv
    rw [real_inner_comm] at hn
    simp only [hf, inner_add_left, hn, Complex.ofReal_add, Complex.ofReal_intCast, mul_add,
      Complex.exp_add]
    rw [mul_comm _ (n : ℂ), Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hshift : ∀ u, f (u + a) = -f u := by
    intro u
    simp only [hf, inner_add_left, ha, Complex.ofReal_add, mul_add, Complex.exp_add]
    have : 2 * π * Complex.I * ((1 / 2 : ℝ) : ℂ) = π * Complex.I := by push_cast; ring
    rw [this, Complex.exp_pi_mul_I, mul_neg_one]
  have := integral_torusMeasure_add_right b hper a
  simp only [hshift, integral_neg] at this
  exact neg_eq_self.1 this

/-- The characters `f_w(u) = e^{2πi⟨u, w⟩}`, `w ∈ Λ^*`, are orthonormal in `L²(Ω, μ)`. -/
theorem integral_exp_mul_conj_exp_torusMeasure {w w' : Euc d}
    (hw : w ∈ dualLattice (latticeOf b)) (hw' : w' ∈ dualLattice (latticeOf b)) :
    ∫ u, Complex.exp (2 * π * Complex.I * (inner ℝ u w : ℝ)) *
        star (Complex.exp (2 * π * Complex.I * (inner ℝ u w' : ℝ))) ∂torusMeasure b =
      if w = w' then 1 else 0 := by
  have h : ∀ u : Euc d, Complex.exp (2 * π * Complex.I * (inner ℝ u w : ℝ)) *
        star (Complex.exp (2 * π * Complex.I * (inner ℝ u w' : ℝ))) =
      Complex.exp (2 * π * Complex.I * (inner ℝ u (w - w') : ℝ)) := by
    intro u
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, inner_sub_right]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.ofReal_sub]
    ring
  simp only [h]
  rw [integral_exp_torusMeasure b (sub_mem hw hw')]
  simp only [sub_eq_zero]

/-- `Δ f_w + 4π² ⟨w, w⟩ f_w = 0`. -/
theorem laplacian_exp_add (w u : Euc d) :
    Laplacian.laplacian (fun u : Euc d ↦ Complex.exp (2 * π * Complex.I * (inner ℝ u w : ℝ))) u +
      4 * π ^ 2 * (inner ℝ w w : ℝ) * Complex.exp (2 * π * Complex.I * (inner ℝ u w : ℝ)) = 0 := by
  set L : Euc d →L[ℝ] ℂ :=
    (2 * π * Complex.I : ℂ) • Complex.ofRealCLM.comp ((innerSL ℝ).flip w)
  have hLa : ∀ x, L x = 2 * π * Complex.I * (inner ℝ x w : ℝ) := fun x ↦ rfl
  simp only [← hLa]
  have h1 : ∀ x, HasFDerivAt (fun u ↦ Complex.exp (L u)) (Complex.exp (L x) • L) x :=
    fun x ↦ L.hasFDerivAt.cexp
  have h2 : fderiv ℝ (fun u ↦ Complex.exp (L u)) = fun x ↦ Complex.exp (L x) • L :=
    funext fun x ↦ (h1 x).fderiv
  have h3 : fderiv ℝ (fun x ↦ Complex.exp (L x) • L) u = (Complex.exp (L u) • L).smulRight L :=
    ((h1 u).smul_const L).fderiv
  set e := stdOrthonormalBasis ℝ (Euc d)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  simp only [iteratedFDeriv_two_apply, h2, h3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, ContinuousLinearMap.smulRight_apply, _root_.smul_apply, smul_eq_mul]
  have h4 : ∑ i, (inner ℝ (e i) w : ℂ) ^ 2 = (inner ℝ w w : ℝ) := by
    rw [← e.sum_inner_mul_inner w w]
    push_cast
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm w, sq]
  have h5 : ∀ i, Complex.exp (L u) * L (e i) * L (e i) =
      -(4 * π ^ 2) * Complex.exp (L u) * (inner ℝ (e i) w : ℂ) ^ 2 := by
    intro i
    rw [hLa (e i)]
    linear_combination (4 * π ^ 2 * Complex.exp (L u) * (inner ℝ (e i) w : ℂ) ^ 2) * Complex.I_sq
  simp only [h5, ← Finset.mul_sum, h4]
  ring

/-- The kernel `K(u, v) = ∑_{w ∈ κ} e^{2πi⟨u - v, w⟩}`, `κ ⊆ Λ^*` finite, is a projection kernel and
its trace is the number of points of `κ`. -/
theorem isProjectionKernel_latticeKernel {κ : Finset (Euc d)}
    (hκ : (κ : Set (Euc d)) ⊆ dualLattice (latticeOf b)) :
    IsProjectionKernel (torusMeasure b) (latticeKernel κ) ∧
      HasTrace (torusMeasure b) (latticeKernel κ) κ.card := by
  set e : Euc d → Euc d → ℂ := fun w u ↦ Complex.exp (2 * π * Complex.I * (inner ℝ u w : ℝ))
    with he
  have hcont : ∀ w, Continuous (e w) := fun w ↦ by fun_prop
  have hstar : ∀ w u,
      star (e w u) = Complex.exp (-(2 * π * Complex.I * (inner ℝ u w : ℝ))) := by
    intro w u
    rw [he, Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, mul_neg, neg_mul]
  have hK : ∀ u v, latticeKernel κ u v = ∑ w ∈ κ, e w u * star (e w v) := by
    intro u v
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hstar, he, ← Complex.exp_add, inner_sub_left, Complex.ofReal_sub, mul_sub, sub_eq_add_neg]
  have hnorm : ∀ w u, ‖e w u‖ = 1 := fun w u ↦ by
    simp [he, Complex.norm_exp]
  have hint : ∀ w w', Integrable (fun u ↦ e w u * star (e w' u)) (torusMeasure b) := by
    intro w w'
    refine Integrable.of_bound ((hcont w).mul (hcont w').star).aestronglyMeasurable 1
      (.of_forall fun u ↦ ?_)
    simp [hnorm]
  have hdiag : ∀ u, latticeKernel κ u u = κ.card := fun u ↦ by
    simp [latticeKernel]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · unfold latticeKernel Function.uncurry
    exact (by fun_prop : Continuous _).measurable
  · intro x
    refine MemLp.of_bound (Continuous.aestronglyMeasurable ?_) κ.card (.of_forall fun y ↦ ?_)
    · unfold latticeKernel
      fun_prop
    · rw [hK]
      refine (norm_sum_le _ _).trans ?_
      simp [hnorm]
  · intro x y
    rw [hK, hK, map_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [map_mul, starRingEnd_apply, starRingEnd_apply, star_star, mul_comm]
  · intro x y
    have hexp : ∀ z, latticeKernel κ x z * latticeKernel κ z y =
        ∑ w ∈ κ, ∑ w' ∈ κ, (e w x * star (e w' y)) * (e w' z * star (e w z)) := by
      intro z
      rw [hK, hK, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun w' _ ↦ by ring
    have horth : ∀ w ∈ κ, ∀ w' ∈ κ,
        ∫ z, e w' z * star (e w z) ∂torusMeasure b = if w' = w then 1 else 0 :=
      fun w hw w' hw' ↦ integral_exp_mul_conj_exp_torusMeasure b (hκ hw') (hκ hw)
    simp only [hexp]
    rw [integral_finsetSum _ fun w _ ↦ integrable_finsetSum _ fun w' _ ↦ (hint w' w).const_mul _,
      hK]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [integral_finsetSum _ fun w' _ ↦ (hint w' w).const_mul _]
    simp only [integral_const_mul]
    rw [Finset.sum_congr rfl fun w' hw' ↦ by rw [horth w hw w' hw']]
    simp [hw]
  · simp only [hdiag]
    exact integrable_const _
  · simp [hdiag]

end PeriodicRiesz
