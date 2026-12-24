/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Defs
public import TauCeti.Algebra.Module.ZLattice.Dual
public import TauCeti.Algebra.Module.ZLattice.Covolume
import PeriodicRiesz.Dpp.Projection

/-!
# Lattices, dual lattices and characters

Section 1.2.1 of the paper: the normalized measure of the torus, and the orthonormality of the
characters `e^{2πi⟨u, w⟩}`, `w ∈ Λ^*`.

## Main results

* `dualLattice_eq_dual`: the dual lattice is `ZLattice.dual Λ` of Tau Ceti, so it is a lattice of
  covolume `|Λ|⁻¹`.
* `mem_dualLattice_latticeOf`, `covolume_latticeOf`: `Λ^* = (A^t)⁻¹ ℤ^d` and `|Λ| = |det A|`.

* `integral_exp_mul_conj_exp_torusMeasure`: the characters are orthonormal on the torus.
* `isProjectionKernel_latticeKernel`: the kernel of a finite set of characters is a projection
  kernel, by `isProjectionKernel_of_orthonormal`.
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

/-- `|e^{2πia}| = 1` for real `a`. -/
theorem norm_exp_two_pi_I_mul (a : ℝ) : ‖Complex.exp (2 * π * Complex.I * (a : ℂ))‖ = 1 := by
  rw [show 2 * (π : ℂ) * Complex.I * (a : ℂ) = ((2 * π * a : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- For `w ∈ Λ^*` the character `x ↦ e^{2πi⟨x, w⟩}` is `Λ`-periodic. -/
theorem exp_two_pi_I_inner_add_of_mem_dualLattice {Λ : Submodule ℤ (Euc d)} {v w : Euc d}
    (hv : v ∈ Λ) (hw : w ∈ dualLattice Λ) (x : Euc d) :
    Complex.exp (2 * π * Complex.I * (inner ℝ (x + v) w : ℝ)) =
      Complex.exp (2 * π * Complex.I * (inner ℝ x w : ℝ)) := by
  obtain ⟨n, hn⟩ := hw v hv
  rw [inner_add_left, real_inner_comm w v, hn, Complex.ofReal_add, mul_add, Complex.exp_add,
    Complex.ofReal_intCast, mul_comm _ (n : ℂ), Complex.exp_int_mul_two_pi_mul_I, mul_one]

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
  have hper : ∀ v ∈ latticeOf b, ∀ x, f (x + v) = f x := fun v hv x ↦
    exp_two_pi_I_inner_add_of_mem_dualLattice hv hw x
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
  set φ : Fin κ.card → Euc d → ℂ := fun i u ↦
    Complex.exp (2 * π * Complex.I * (inner ℝ u (κ.equivFin.symm i : Euc d) : ℝ)) with hφ
  have hK : latticeKernel κ = fun x y ↦ ∑ i, φ i x * star (φ i y) := by
    funext x y
    rw [latticeKernel, ← Finset.sum_coe_sort κ, ← κ.equivFin.symm.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [hφ]
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, inner_sub_left]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.ofReal_sub]
    ring_nf
  have hcont : ∀ i, Continuous (φ i) := fun i ↦ by fun_prop
  rw [hK]
  refine isProjectionKernel_of_orthonormal (fun i ↦ (hcont i).measurable)
    (fun i ↦ .of_bound (hcont i).aestronglyMeasurable 1
      (.of_forall fun u ↦ (norm_exp_two_pi_I_mul _).le)) fun i j ↦ ?_
  rw [integral_exp_mul_conj_exp_torusMeasure b (hκ (κ.equivFin.symm i).property)
    (hκ (κ.equivFin.symm j).property)]
  exact if_congr (by rw [Subtype.coe_inj, Equiv.apply_eq_iff_eq]) rfl rfl

end PeriodicRiesz
