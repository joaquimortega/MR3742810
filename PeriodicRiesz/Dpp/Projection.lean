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

## Implementation notes

The functions `φ_i` are `x ↦ ⟪K(·, x), e_i⟫`, where `e_i` is an orthonormal basis of the
span `H` in `L²(μ)` of the functions `K(·, x)`; they are defined at every point. The bound
`dim H ≤ n` is Bessel's inequality integrated over `x`. No σ-finiteness of `μ` is used.
-/

public section

open MeasureTheory Set Filter Topology

namespace PeriodicRiesz

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {n : ℕ} {K : X → X → ℂ}

namespace IsProjectionKernel

/-- The function `K(·, x)` is square integrable. -/
private theorem memLp_left (hK : IsProjectionKernel μ K) (x : X) :
    MemLp (fun z ↦ K z x) 2 μ := by
  have h : star (K x) = fun z ↦ K z x := funext fun z ↦ hK.conj_apply x z
  exact h ▸ (hK.memLp x).star

/-- The class of `K(·, x)` in `L²(μ)`. -/
private noncomputable def kvec (hK : IsProjectionKernel μ K) (x : X) : Lp ℂ 2 μ :=
  (hK.memLp_left x).toLp _

private theorem coeFn_kvec (hK : IsProjectionKernel μ K) (x : X) :
    hK.kvec x =ᵐ[μ] fun z ↦ K z x :=
  (hK.memLp_left x).coeFn_toLp

private theorem inner_kvec (hK : IsProjectionKernel μ K) (x y : X) :
    inner ℂ (hK.kvec x) (hK.kvec y) = K x y := by
  rw [L2.inner_def, ← hK.integral_mul x y]
  refine integral_congr_ae ?_
  filter_upwards [hK.coeFn_kvec x, hK.coeFn_kvec y] with z hx hy
  rw [hx, hy, RCLike.inner_apply, hK.conj_apply, mul_comm]

private theorem norm_kvec_sq (hK : IsProjectionKernel μ K) (x : X) :
    ‖hK.kvec x‖ ^ 2 = (K x x).re := by
  rw [← hK.inner_kvec x x]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

/-- The span `H` of the functions `K(·, x)`. -/
private noncomputable def range (hK : IsProjectionKernel μ K) : Submodule ℂ (Lp ℂ 2 μ) :=
  Submodule.span ℂ (Set.range hK.kvec)

private theorem kvec_mem (hK : IsProjectionKernel μ K) (x : X) : hK.kvec x ∈ hK.range :=
  Submodule.subset_span (mem_range_self x)

/-- The reproducing property: `x ↦ ⟪K(·, x), h⟫` represents `h ∈ H`. -/
private theorem coeFn_ae_eq_inner (hK : IsProjectionKernel μ K) {h : Lp ℂ 2 μ}
    (hh : h ∈ hK.range) : h =ᵐ[μ] fun x ↦ inner ℂ (hK.kvec x) h := by
  induction hh using Submodule.span_induction with
  | mem h hh =>
    obtain ⟨y, rfl⟩ := hh
    simpa only [hK.inner_kvec] using hK.coeFn_kvec y
  | zero =>
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
    rw [hx, inner_zero_right, Pi.zero_apply]
  | add f g _ _ hf hg =>
    filter_upwards [Lp.coeFn_add f g, hf, hg] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, inner_add_right]
  | smul c f _ hf =>
    filter_upwards [Lp.coeFn_smul c f, hf] with x h1 h2
    rw [h1, Pi.smul_apply, h2, inner_smul_right, smul_eq_mul]

private theorem measurable_inner (hK : IsProjectionKernel μ K) {h : Lp ℂ 2 μ}
    (hh : h ∈ hK.range) : Measurable fun x ↦ inner ℂ (hK.kvec x) h := by
  induction hh using Submodule.span_induction with
  | mem h hh =>
    obtain ⟨y, rfl⟩ := hh
    simp only [hK.inner_kvec]
    exact hK.measurable.of_uncurry_right
  | zero => simp
  | add f g _ _ hf hg =>
    simp only [inner_add_right]
    exact hf.add hg
  | smul c f _ hf =>
    simp only [inner_smul_right]
    exact hf.const_mul c

end IsProjectionKernel

private theorem integral_mul_star_eq_inner (f g : Lp ℂ 2 μ) :
    ∫ x, f x * star (g x) ∂μ = inner ℂ g f := by
  rw [L2.inner_def]
  rfl

private theorem integral_norm_sq_eq (f : Lp ℂ 2 μ) : ∫ x, ‖f x‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
  have h : ∫ x, f x * star (f x) ∂μ = ((∫ x, ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (.of_forall fun x ↦ by simp [Complex.mul_conj'])
  rw [integral_mul_star_eq_inner, inner_self_eq_norm_sq_to_K] at h
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_pow]
  exact h.symm

/-- An orthonormal system of the span `H` has at most `n` elements. -/
private theorem IsProjectionKernel.card_le_of_orthonormal (hK : IsProjectionKernel μ K)
    (hn : HasTrace μ K n) {m : ℕ} {e : Fin m → Lp ℂ 2 μ} (he : Orthonormal ℂ e)
    (hmem : ∀ i, e i ∈ hK.range) : m ≤ n := by
  have hint (i : Fin m) : Integrable (fun x ↦ ‖inner ℂ (hK.kvec x) (e i)‖ ^ 2) μ :=
    ((Lp.memLp (e i)).integrable_norm_pow two_ne_zero).congr <| by
      filter_upwards [hK.coeFn_ae_eq_inner (hmem i)] with x hx
      rw [hx]
  have hone (i : Fin m) : ∫ x, ‖inner ℂ (hK.kvec x) (e i)‖ ^ 2 ∂μ = 1 := by
    have h : ∫ x, ‖inner ℂ (hK.kvec x) (e i)‖ ^ 2 ∂μ = ∫ x, ‖e i x‖ ^ 2 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hK.coeFn_ae_eq_inner (hmem i)] with x hx
      rw [hx]
    rw [h, integral_norm_sq_eq, he.1 i, one_pow]
  have hbessel (x : X) : ∑ i, ‖inner ℂ (hK.kvec x) (e i)‖ ^ 2 ≤ (K x x).re := by
    rw [← hK.norm_kvec_sq x]
    simp_rw [norm_inner_symm (hK.kvec x)]
    exact he.sum_inner_products_le _
  have h := integral_mono (integrable_finsetSum _ fun i _ ↦ hint i) hn.1.re hbessel
  rw [integral_finsetSum _ fun i _ ↦ hint i, integral_re hn.1, hn.2] at h
  simpa [hone] using h

/-- The diagonal of a projection kernel is real and nonnegative. -/
theorem IsProjectionKernel.apply_self_nonneg (hK : IsProjectionKernel μ K) (x : X) :
    0 ≤ (K x x).re ∧ (K x x).im = 0 := by
  refine ⟨hK.norm_kvec_sq x ▸ sq_nonneg _, ?_⟩
  exact Complex.conj_eq_iff_im.1 (hK.conj_apply x x)

/-- `|K(x, y)|² ≤ K(x, x) K(y, y)`. -/
theorem IsProjectionKernel.norm_sq_le (hK : IsProjectionKernel μ K) (x y : X) :
    ‖K x y‖ ^ 2 ≤ (K x x).re * (K y y).re := by
  rw [← hK.norm_kvec_sq x, ← hK.norm_kvec_sq y, ← mul_pow, ← hK.inner_kvec x y]
  gcongr
  exact norm_inner_le_norm _ _

/-- The kernel of a finite orthonormal system is a projection kernel, and its trace is the number of
functions. -/
theorem isProjectionKernel_of_orthonormal {φ : Fin n → X → ℂ} (hm : ∀ i, Measurable (φ i))
    (hφ : ∀ i, MemLp (φ i) 2 μ)
    (ho : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0) :
    IsProjectionKernel μ (fun x y ↦ ∑ i, φ i x * star (φ i y)) ∧
      HasTrace μ (fun x y ↦ ∑ i, φ i x * star (φ i y)) n := by
  have hint (i j : Fin n) : Integrable (fun x ↦ φ i x * star (φ j x)) μ :=
    (hφ i).integrable_mul (hφ j).star
  refine ⟨⟨?_, fun x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩, ?_, ?_⟩
  · exact Finset.measurable_sum _ fun i _ ↦
      ((hm i).comp measurable_fst).mul
        (continuous_star.measurable.comp ((hm i).comp measurable_snd))
  · exact memLp_finsetSum _ fun i _ ↦ (hφ i).star.const_mul (φ i x)
  · simp [mul_comm]
  · have h (z : X) : (∑ i, φ i x * star (φ i z)) * ∑ j, φ j z * star (φ j y) =
        ∑ i, ∑ j, φ i x * star (φ j y) * (φ j z * star (φ i z)) := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [h]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hint j i).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hint j i).const_mul _]
    simp only [integral_const_mul, ho]
    simp
  · exact integrable_finsetSum _ fun i _ ↦ hint i i
  · rw [integral_finsetSum _ fun i _ ↦ hint i i]
    simp only [ho]
    simp

/-- A projection kernel with trace `n` is the kernel of an orthonormal system of `n` functions. The
identity holds at every point. -/
theorem IsProjectionKernel.exists_orthonormal (hK : IsProjectionKernel μ K)
    (hn : HasTrace μ K n) :
    ∃ φ : Fin n → X → ℂ, (∀ i, Measurable (φ i)) ∧ (∀ i, MemLp (φ i) 2 μ) ∧
      (∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0) ∧
      ∀ x y, K x y = ∑ i, φ i x * star (φ i y) := by
  have hrank : Module.rank ℂ hK.range ≤ n := by
    refine rank_le fun s hs ↦ ?_
    have hv : LinearIndependent ℂ fun i : Fin s.card ↦ (s.equivFin.symm i : hK.range) :=
      hs.comp _ s.equivFin.symm.injective
    exact hK.card_le_of_orthonormal hn
      ((InnerProductSpace.gramSchmidtNormed_orthonormal hv).comp_linearIsometry
        hK.range.subtypeₗᵢ) fun i ↦ Subtype.prop _
  have : FiniteDimensional ℂ hK.range :=
    Module.rank_lt_aleph0_iff.1 (hrank.trans_lt Cardinal.natCast_lt_aleph0)
  let e := stdOrthonormalBasis ℂ hK.range
  let φ : Fin (Module.finrank ℂ hK.range) → X → ℂ :=
    fun i x ↦ inner ℂ (hK.kvec x) (e i : Lp ℂ 2 μ)
  have hae (i) : (e i : Lp ℂ 2 μ) =ᵐ[μ] φ i := hK.coeFn_ae_eq_inner (e i).property
  have hm (i) : Measurable (φ i) := hK.measurable_inner (e i).property
  have hφ (i) : MemLp (φ i) 2 μ := (Lp.memLp (e i : Lp ℂ 2 μ)).ae_eq (hae i)
  have ho (i j) : ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0 := by
    have h : ∫ x, φ i x * star (φ j x) ∂μ =
        ∫ x, (e i : Lp ℂ 2 μ) x * star ((e j : Lp ℂ 2 μ) x) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hae i, hae j] with x h1 h2
      rw [h1, h2]
    rw [h, integral_mul_star_eq_inner, ← Submodule.coe_inner, e.inner_eq_ite]
    simp only [eq_comm]
  have hker (x y : X) : K x y = ∑ i, φ i x * star (φ i y) := by
    have h := e.sum_inner_mul_inner ⟨_, hK.kvec_mem x⟩ ⟨_, hK.kvec_mem y⟩
    simp only [Submodule.coe_inner, hK.inner_kvec] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← starRingEnd_apply, inner_conj_symm]
  have hcard : Module.finrank ℂ hK.range = n := by
    have h := (isProjectionKernel_of_orthonormal hm hφ ho).2.2
    simp only [← hker] at h
    exact_mod_cast h.symm.trans hn.2
  have key : ∃ ψ : Fin (Module.finrank ℂ hK.range) → X → ℂ, (∀ i, Measurable (ψ i)) ∧
      (∀ i, MemLp (ψ i) 2 μ) ∧
      (∀ i j, ∫ x, ψ i x * star (ψ j x) ∂μ = if i = j then 1 else 0) ∧
      ∀ x y, K x y = ∑ i, ψ i x * star (ψ i y) := ⟨φ, hm, hφ, ho, hker⟩
  rw [hcard] at key
  exact key

end PeriodicRiesz
