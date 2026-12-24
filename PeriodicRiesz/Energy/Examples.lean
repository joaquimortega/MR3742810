/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Potential.Lattice
public import TauCeti.Analysis.Fourier.Torus.Projection
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
public import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# The examples of Section 1.2.2

The lattice `ℤ^d`: the kernel of a cube of frequencies is a product of Dirichlet kernels, and the
characters with frequencies on a sphere span an eigenspace of the Laplacian.

## Implementation notes

NOTEBOOK: Section 1.2.2 of the paper prints the Dirichlet kernel `sin((N + 1/2)x) / sin(x/2)`, which
is the one for the period `2π`; for the torus `ℝ^d / ℤ^d` it is `sin((2N + 1)πx) / sin(πx)`.

The inclusion of the eigenspace in the span of the characters is proved with the Fourier
coefficients: integration by parts on the torus gives `(|n|² - N) c_n = 0`, and a continuous
periodic function with vanishing Fourier coefficients is zero.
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
  have h : ∀ n : Fin d → ℤ, ∑ i, n i • stdBasis d i = intVec n := by
    intro n
    ext j
    simp [stdBasis, intVec, Pi.single_apply]
  rw [latticeOf, Submodule.mem_span_range_iff_exists_fun]
  simp only [h, eq_comm]

/-- `ℤ^d` is its own dual. -/
theorem dualLattice_stdBasis : dualLattice (latticeOf (stdBasis d)) = latticeOf (stdBasis d) := by
  rw [dualLattice_eq_dual, latticeOf, stdBasis, OrthonormalBasis.coe_toBasis]
  exact ZLattice.dual_span_orthonormalBasis _

/-- The frequencies `λ ∈ ℤ^d` with `‖λ‖_∞ ≤ N`. -/
@[expose] noncomputable def cubeFrequencies (d N : ℕ) : Finset (Euc d) :=
  (Finset.Icc (fun _ : Fin d ↦ -(N : ℤ)) fun _ ↦ (N : ℤ)).map
    ⟨intVec, fun m n h ↦ funext fun i ↦ by simpa [intVec] using congrArg (fun x : Euc d ↦ x i) h⟩

/-- The process with the frequencies of the cube has `(2N + 1)^d` points. -/
theorem card_cubeFrequencies (N : ℕ) : (cubeFrequencies d N).card = (2 * N + 1) ^ d := by
  have h : (N : ℤ) + 1 + N = ((2 * N + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [cubeFrequencies, Finset.card_map, Pi.card_Icc]
  simp only [Int.card_Icc, sub_neg_eq_add, h, Int.toNat_natCast, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- The sum of the characters of frequency `|k| ≤ N` in one variable, times `sin(πx)`. -/
private theorem sum_exp_Icc_mul_sin (N : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.Icc (-(N : ℤ)) N, Complex.exp (2 * π * Complex.I * (x * k : ℝ))) *
        (Real.sin (π * x) : ℂ) = (Real.sin ((2 * N + 1) * π * x) : ℂ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hI : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert (-((N : ℤ) + 1)) (insert ((N : ℤ) + 1) (Finset.Icc (-(N : ℤ)) N)) := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have h1 : -((N : ℤ) + 1) ∉ insert ((N : ℤ) + 1) (Finset.Icc (-(N : ℤ)) N) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have h2 : (N : ℤ) + 1 ∉ Finset.Icc (-(N : ℤ)) N := by
      simp
    have h3 : Complex.exp (2 * π * Complex.I * (x * (-((N : ℤ) + 1) : ℤ) : ℝ)) +
        Complex.exp (2 * π * Complex.I * (x * ((N : ℤ) + 1 : ℤ) : ℝ)) =
          2 * Complex.cos (2 * π * x * (N + 1)) := by
      rw [Complex.two_cos, add_comm]
      congr 2 <;> push_cast <;> ring
    have h4 : (Real.sin ((2 * (N + 1 : ℕ) + 1) * π * x) : ℂ) =
        Real.sin ((2 * N + 1) * π * x) +
          2 * Complex.cos (2 * π * x * (N + 1)) * Real.sin (π * x) := by
      have e1 : (2 * ((N + 1 : ℕ) : ℝ) + 1) * π * x = 2 * π * x * (N + 1) + π * x := by
        push_cast; ring
      have e2 : (2 * (N : ℝ) + 1) * π * x = 2 * π * x * (N + 1) - π * x := by ring
      rw [e1, e2, Real.sin_add, Real.sin_sub]
      push_cast
      ring
    rw [hI, Finset.sum_insert h1, Finset.sum_insert h2, ← add_assoc, h3, add_mul, ih, h4, add_comm]

/-- The kernel of the cube `‖λ‖_∞ ≤ N` is `∏_j D_N(u_j - v_j)`, with
`D_N(x) = sin((2N + 1)πx) / sin(πx)`. The paper prints `sin((N + 1/2)x) / sin(x/2)`, the Dirichlet
kernel for the period `2π`. -/
theorem latticeKernel_cubeFrequencies (N : ℕ) {u v : Euc d} (h : ∀ j, ∀ k : ℤ, u j - v j ≠ k) :
    latticeKernel (cubeFrequencies d N) u v =
      ((∏ j, Real.sin ((2 * N + 1) * π * (u j - v j)) / Real.sin (π * (u j - v j)) : ℝ) : ℂ) := by
  have hsin : ∀ j, Real.sin (π * (u j - v j)) ≠ 0 := by
    intro j hj
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hj
    exact h j k (mul_right_cancel₀ Real.pi_ne_zero (by rw [hk, mul_comm]))
  have hprod : ∀ n : Fin d → ℤ,
      Complex.exp (2 * π * Complex.I * (inner ℝ (u - v) (intVec n) : ℝ)) =
        ∏ j, Complex.exp (2 * π * Complex.I * ((u j - v j) * n j : ℝ)) := by
    intro n
    rw [← Complex.exp_sum, ← Finset.mul_sum, ← Complex.ofReal_sum, PiLp.inner_apply]
    simp [intVec, mul_comm]
  have h1 : ∀ j, ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        Complex.exp (2 * π * Complex.I * ((u j - v j) * k : ℝ)) =
      ((Real.sin ((2 * N + 1) * π * (u j - v j)) / Real.sin (π * (u j - v j)) : ℝ) : ℂ) := by
    intro j
    rw [Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.2 (hsin j)),
      sum_exp_Icc_mul_sin]
  rw [latticeKernel, cubeFrequencies, Finset.sum_map, Complex.ofReal_prod]
  simp only [← h1]
  rw [Finset.prod_univ_sum]
  exact Finset.sum_congr rfl fun n _ ↦ hprod n

/-- The points `λ ∈ ℤ^d` with `λ_1² + ⋯ + λ_d² = N`; their number is `r_d(N)`. -/
@[expose] def sphereFrequencies (d N : ℕ) : Finset (Fin d → ℤ) :=
  (Finset.Icc (fun _ ↦ -(N : ℤ)) fun _ ↦ (N : ℤ)).filter fun n ↦ ∑ i, n i ^ 2 = N

/-- The bound for the coordinates in the definition of `sphereFrequencies` is not a restriction. -/
theorem mem_sphereFrequencies {N : ℕ} {n : Fin d → ℤ} :
    n ∈ sphereFrequencies d N ↔ ∑ i, n i ^ 2 = N := by
  rw [sphereFrequencies, Finset.mem_filter, and_iff_right_iff_imp, Finset.mem_Icc]
  intro h
  have hi : ∀ i, n i ^ 2 ≤ (N : ℤ) := fun i ↦
    h ▸ Finset.single_le_sum (fun j _ ↦ sq_nonneg (n j)) (Finset.mem_univ i)
  exact ⟨fun i ↦ neg_le.1 ((Int.le_self_sq _).trans (by rw [neg_sq]; exact hi i)),
    fun i ↦ (Int.le_self_sq _).trans (hi i)⟩

/-- `r_2(4) = 4`. -/
theorem card_sphereFrequencies_two_four : (sphereFrequencies 2 4).card = 4 := by
  decide

/-- The character `u ↦ e^{2πi⟨u, w⟩}`. -/
private noncomputable def character (w u : Euc d) : ℂ :=
  Complex.exp (2 * π * Complex.I * (inner ℝ u w : ℝ))

private theorem contDiff_character (w : Euc d) {k : WithTop ℕ∞} : ContDiff ℝ k (character w) :=
  (contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_id.inner ℝ contDiff_const))).cexp

private theorem character_periodic (m : Fin d → ℤ) :
    ∀ v ∈ latticeOf (stdBasis d), ∀ x, character (intVec m) (x + v) = character (intVec m) x := by
  intro v hv x
  have hm : intVec m ∈ dualLattice (latticeOf (stdBasis d)) := by
    rw [dualLattice_stdBasis, mem_latticeOf_stdBasis]
    exact ⟨m, rfl⟩
  obtain ⟨k, hk⟩ := hm v hv
  rw [real_inner_comm] at hk
  simp only [character, inner_add_left, hk, Complex.ofReal_add, Complex.ofReal_intCast, mul_add,
    Complex.exp_add]
  rw [mul_comm _ (k : ℂ), Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem intVec_neg (m : Fin d → ℤ) : intVec (-m) = -intVec m := by
  ext i
  simp [intVec]

private theorem latticePoint_eq_intVec (m : Fin d → ℤ) : TauCeti.latticePoint m = intVec m := by
  ext i
  simp [intVec]

private theorem intVec_injective : Function.Injective (intVec (d := d)) := fun m n h ↦
  funext fun i ↦ by simpa [intVec] using congrArg (fun x : Euc d ↦ x i) h

private theorem integral_character_mul_character_neg (n m : Fin d → ℤ) :
    ∫ u, character (intVec n) u * character (-intVec m) u ∂torusMeasure (stdBasis d) =
      if n = m then 1 else 0 := by
  have hmem : ∀ k : Fin d → ℤ, intVec k ∈ dualLattice (latticeOf (stdBasis d)) := fun k ↦ by
    rw [dualLattice_stdBasis, mem_latticeOf_stdBasis]
    exact ⟨k, rfl⟩
  have h : ∀ u : Euc d, character (-intVec m) u =
      star (Complex.exp (2 * π * Complex.I * (inner ℝ u (intVec m) : ℝ))) := by
    intro u
    rw [character, Complex.star_def, ← Complex.exp_conj, inner_neg_right]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.ofReal_neg,
      mul_neg, neg_mul]
  simp only [h]
  exact (integral_exp_mul_conj_exp_torusMeasure (stdBasis d) (hmem n) (hmem m)).trans
    (if_congr intVec_injective.eq_iff rfl rfl)

private theorem integrable_torusMeasure_of_continuous {f : Euc d → ℂ} (hf : Continuous f) :
    Integrable f (torusMeasure (stdBasis d)) := by
  rw [integrable_torusMeasure_iff]
  exact (hf.continuousOn.integrableOn_compact
    (ZSpan.fundamentalDomain_isBounded (stdBasis d)).isCompact_closure).mono_set subset_closure

/-- The integral over the torus of a derivative of a periodic `C¹` function vanishes. -/
private theorem integral_fderiv_torusMeasure {h : Euc d → ℂ} (h1 : ContDiff ℝ 1 h)
    (hper : ∀ v ∈ latticeOf (stdBasis d), ∀ x, h (x + v) = h x) (a : Euc d) :
    ∫ u, fderiv ℝ h u a ∂torusMeasure (stdBasis d) = 0 := by
  have hc : Continuous fun p : Euc d × ℝ ↦ fderiv ℝ h (p.1 + p.2 • a) a :=
    ((h1.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const
  obtain ⟨C, hC⟩ := ((ZSpan.fundamentalDomain_isBounded (stdBasis d)).isCompact_closure.prod
    (isCompact_closedBall (0 : ℝ) 1)).exists_bound_of_continuousOn hc.continuousOn
  have hcont : ∀ t : ℝ, Continuous fun u ↦ h (u + t • a) := fun t ↦
    h1.continuous.comp (by fun_prop)
  have hmem : ∀ᵐ u ∂torusMeasure (stdBasis d), u ∈ ZSpan.fundamentalDomain (stdBasis d) :=
    Measure.ae_smul_measure
      (ae_restrict_mem (ZSpan.fundamentalDomain_measurableSet (stdBasis d))) _
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := torusMeasure (stdBasis d)) (F := fun t u ↦ h (u + t • a))
    (F' := fun t u ↦ fderiv ℝ h (u + t • a) a) (x₀ := 0) (s := Metric.ball 0 1)
    (bound := fun _ ↦ C) (Metric.ball_mem_nhds 0 one_pos)
    (.of_forall fun t ↦ (hcont t).aestronglyMeasurable)
    (integrable_torusMeasure_of_continuous (hcont 0))
    (hc.comp (by fun_prop : Continuous fun u : Euc d ↦ (u, (0 : ℝ)))).aestronglyMeasurable
    (hmem.mono fun u hu t ht ↦
      hC (u, t) ⟨subset_closure hu, Metric.ball_subset_closedBall ht⟩)
    (integrable_const C)
    (.of_forall fun u t _ ↦ by
      have hl : HasDerivAt (fun t : ℝ ↦ u + t • a) a t := by
        simpa using ((hasDerivAt_id t).smul_const a).const_add u
      exact (h1.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hl)).2
  have hconst : (fun t : ℝ ↦ ∫ u, h (u + t • a) ∂torusMeasure (stdBasis d)) =
      fun _ ↦ ∫ u, h u ∂torusMeasure (stdBasis d) :=
    funext fun t ↦ integral_torusMeasure_add_right (stdBasis d) hper (t • a)
  rw [hconst] at key
  simpa using key.unique (hasDerivAt_const _ _)

/-- Integration by parts against a character. -/
private theorem integral_fderiv_mul_character {h : Euc d → ℂ} (h1 : ContDiff ℝ 1 h)
    (hper : ∀ v ∈ latticeOf (stdBasis d), ∀ x, h (x + v) = h x) (a : Euc d) (m : Fin d → ℤ) :
    ∫ u, fderiv ℝ h u a * character (-intVec m) u ∂torusMeasure (stdBasis d) =
      2 * π * Complex.I * (inner ℝ a (intVec m) : ℝ) *
        ∫ u, h u * character (-intVec m) u ∂torusMeasure (stdBasis d) := by
  set χ := character (-intVec m) with hχ
  set c : ℂ := 2 * π * Complex.I * (inner ℝ a (intVec m) : ℝ)
  have hχ1 : ContDiff ℝ 1 χ := contDiff_character _
  have hdχ : ∀ u, fderiv ℝ χ u a = -c * χ u := by
    intro u
    set L : Euc d →L[ℝ] ℂ :=
      (2 * π * Complex.I : ℂ) • Complex.ofRealCLM.comp ((innerSL ℝ).flip (-intVec m))
    have hL : χ = fun u ↦ Complex.exp (L u) := rfl
    rw [hL, (L.hasFDerivAt.cexp (x := u)).fderiv]
    have : L a = -c := by
      change 2 * π * Complex.I * (inner ℝ a (-intVec m) : ℝ) = -c
      rw [inner_neg_right, Complex.ofReal_neg, mul_neg]
    rw [_root_.smul_apply, this, smul_eq_mul, mul_comm]
  have hχper : ∀ v ∈ latticeOf (stdBasis d), ∀ x, χ (x + v) = χ x := by
    rw [hχ, ← intVec_neg]
    exact character_periodic _
  have key := integral_fderiv_torusMeasure (h := fun u ↦ h u * χ u) (h1.mul hχ1)
    (fun v hv x ↦ by rw [hper v hv, hχper v hv]) a
  have hd : ∀ u, fderiv ℝ (fun u ↦ h u * χ u) u a =
      fderiv ℝ h u a * χ u - c * (h u * χ u) := by
    intro u
    rw [fderiv_fun_mul (h1.differentiable one_ne_zero u) (hχ1.differentiable one_ne_zero u)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hdχ]
    ring
  simp only [hd] at key
  have hi1 : Integrable (fun u ↦ fderiv ℝ h u a * χ u) (torusMeasure (stdBasis d)) :=
    integrable_torusMeasure_of_continuous
      (((h1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hχ1.continuous)
  have hi2 : Integrable (fun u ↦ c * (h u * χ u)) (torusMeasure (stdBasis d)) :=
    (integrable_torusMeasure_of_continuous (h1.continuous.mul hχ1.continuous)).const_mul c
  rw [integral_sub hi1 hi2, integral_const_mul, sub_eq_zero] at key
  exact key

/-- A continuous `ℤ^d`-periodic function whose Fourier coefficients vanish is zero. -/
private theorem eq_zero_of_integral_mul_character {g : Euc d → ℂ} (hg : Continuous g)
    (hper : ∀ v ∈ latticeOf (stdBasis d), ∀ x, g (x + v) = g x)
    (h0 : ∀ m : Fin d → ℤ,
      ∫ u, g u * character (-intVec m) u ∂torusMeasure (stdBasis d) = 0) :
    g = 0 := by
  set G : UnitAddTorus (Fin d) → ℂ := fun t ↦ g (UnitAddTorus.toEuclideanSpaceIoc t) with hG
  have hGg : ∀ y, G (TauCeti.UnitAddTorus.proj y) = g y := by
    intro y
    obtain ⟨n, hn⟩ := TauCeti.UnitAddTorus.proj_eq_proj_iff.1
      (UnitAddTorus.proj_toEuclideanSpaceIoc (TauCeti.UnitAddTorus.proj y))
    have hmem : TauCeti.latticePoint n ∈ latticeOf (stdBasis d) :=
      mem_latticeOf_stdBasis.2 ⟨n, latticePoint_eq_intVec n⟩
    have := hper _ hmem y
    rwa [hn, add_sub_cancel] at this
  have hGc : Continuous G := by
    refine TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap.continuous_iff.2 ?_
    have : (G ∘ fun (x : Fin d → ℝ) i ↦ (x i : UnitAddCircle)) = g ∘ WithLp.toLp 2 :=
      funext fun x ↦ by
        have hp : TauCeti.UnitAddTorus.proj (WithLp.toLp 2 x) =
            fun i ↦ (x i : UnitAddCircle) :=
          funext fun i ↦ TauCeti.UnitAddTorus.proj_apply _ i
        rw [Function.comp_apply, Function.comp_apply, ← hp, hGg]
    rw [this]
    exact hg.comp (PiLp.continuous_toLp 2 _)
  have hcube : ZSpan.fundamentalDomain (stdBasis d) =ᵐ[volume]
      {v : Euc d | ∀ i, v i ∈ Ioc (0 : ℝ) 1} := by
    have h1 : ZSpan.fundamentalDomain (stdBasis d) = {v : Euc d | ∀ i, v i ∈ Ico (0 : ℝ) 1} := by
      ext v
      simp [ZSpan.mem_fundamentalDomain, stdBasis]
    have h2 : {v : Euc d | ∀ i, v i ∈ Ico (0 : ℝ) 1} =ᵐ[volume]
        {v : Euc d | ∀ i, v i ∈ Icc (0 : ℝ) 1} := by
      have h := (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.preimage_ae_eq
        (Measure.pi_Ico_ae_eq_pi_Icc (s := univ) (f := fun _ : Fin d ↦ (0 : ℝ)) (g := fun _ ↦ 1))
      convert h using 1 <;> ext v <;> simp only [mem_ofPred_eq, mem_preimage, mem_univ_pi]
    rw [h1]
    exact h2.trans TauCeti.UnitAddTorus.setOf_forall_mem_Ioc_ae_eq_Icc.symm
  have hcoeff : ∀ m, UnitAddTorus.mFourierCoeff G m = 0 := by
    intro m
    have hpt : ∀ t : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-m) t • G t =
        g (UnitAddTorus.toEuclideanSpaceIoc t) *
          character (-intVec m) (UnitAddTorus.toEuclideanSpaceIoc t) := by
      intro t
      conv_lhs => arg 1; rw [← UnitAddTorus.proj_toEuclideanSpaceIoc t]
      rw [TauCeti.UnitAddTorus.mFourier_proj, Real.fourierChar_apply, smul_eq_mul, mul_comm,
        latticePoint_eq_intVec, intVec_neg]
      simp only [hG, character]
      congr 2
      push_cast
      ring
    have h := h0 m
    rw [integral_torusMeasure_eq, smul_eq_zero, inv_eq_zero] at h
    have h' := h.resolve_left (ZLattice.covolume_pos _ _).ne'
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    simp only [hpt]
    rw [UnitAddTorus.measurePreserving_toEuclideanSpaceIoc_volume.integral_comp
      UnitAddTorus.measurableEmbedding_toEuclideanSpaceIoc
      (fun v ↦ g v * character (-intVec m) v), ← setIntegral_congr_set hcube]
    exact h'
  funext y
  have hsum := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := ⟨G, hGc⟩)
    (summable_zero.congr fun m ↦ (hcoeff m).symm) (TauCeti.UnitAddTorus.proj y)
  simp only [ContinuousMap.coe_mk, hcoeff, zero_smul, hGg] at hsum
  exact hsum.unique hasSum_zero

/-- The characters of frequency on the sphere are eigenfunctions of the Laplacian. -/
private theorem laplacian_character {N : ℕ} {n : Fin d → ℤ} (hn : n ∈ sphereFrequencies d N)
    (x : Euc d) :
    Laplacian.laplacian (character (intVec n)) x = -(4 * π ^ 2 * N) * character (intVec n) x := by
  have hN : inner ℝ (intVec n) (intVec n) = (N : ℝ) := by
    have h := congrArg (Int.cast : ℤ → ℝ) (mem_sphereFrequencies.1 hn)
    push_cast at h
    rw [PiLp.inner_apply, ← h]
    simp [intVec, sq]
  have h := eq_neg_of_add_eq_zero_left (laplacian_exp_add (intVec n) x)
  rw [hN] at h
  unfold character
  rw [h]
  push_cast
  ring

/-- The characters `e^{2πi⟨u, λ⟩}`, `λ ∈ ℤ^d`, `|λ|² = N`, span the space of the `ℤ^d`-periodic
eigenfunctions of the Laplacian of eigenvalue `-4π² N`. -/
theorem mem_span_exp_iff {N : ℕ} {f : Euc d → ℂ} :
    f ∈ Submodule.span ℂ ((fun (n : Fin d → ℤ) (u : Euc d) ↦
        Complex.exp (2 * π * Complex.I * (inner ℝ u (intVec n) : ℝ))) '' sphereFrequencies d N) ↔
      ContDiff ℝ 2 f ∧ (∀ v ∈ latticeOf (stdBasis d), ∀ x, f (x + v) = f x) ∧
        ∀ x, Laplacian.laplacian f x = -(4 * π ^ 2 * N) * f x := by
  change f ∈ Submodule.span ℂ
    ((fun n ↦ character (intVec n)) '' (sphereFrequencies d N : Set (Fin d → ℤ))) ↔ _
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨n, hn, rfl⟩ := hg
      exact ⟨contDiff_character _, character_periodic n, laplacian_character hn⟩
    | zero =>
      refine ⟨contDiff_const, fun _ _ _ ↦ rfl, fun x ↦ ?_⟩
      rw [show (0 : Euc d → ℂ) = fun _ ↦ 0 from rfl, InnerProductSpace.laplacian_const]
      simp
    | add g h _ _ hg hh =>
      refine ⟨hg.1.add hh.1, fun v hv x ↦ ?_, fun x ↦ ?_⟩
      · simp only [Pi.add_apply, hg.2.1 v hv, hh.2.1 v hv]
      · rw [hg.1.contDiffAt.laplacian_add hh.1.contDiffAt, hg.2.2, hh.2.2, Pi.add_apply, mul_add]
    | smul c g _ hg =>
      refine ⟨hg.1.const_smul c, fun v hv x ↦ ?_, fun x ↦ ?_⟩
      · simp only [Pi.smul_apply, hg.2.1 v hv]
      · have h := hg.1.contDiffAt.laplacian_CLM_comp_left (x := x)
          (l := (ContinuousLinearMap.mul ℂ ℂ c).restrictScalars ℝ)
        have e : ((ContinuousLinearMap.mul ℂ ℂ c).restrictScalars ℝ) ∘ g = c • g := rfl
        rw [e] at h
        rw [h, Function.comp_apply, hg.2.2, Pi.smul_apply, smul_eq_mul,
          ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.mul_apply']
        ring
  · rintro ⟨hf2, hper, hΔ⟩
    set μ := torusMeasure (stdBasis d)
    set c : (Fin d → ℤ) → ℂ := fun m ↦ ∫ u, f u * character (-intVec m) u ∂μ with hc
    set e := EuclideanSpace.basisFun (Fin d) ℝ
    have hf1 : ContDiff ℝ 1 f := hf2.of_le one_le_two
    have hdf : ∀ a, ContDiff ℝ 1 fun u ↦ fderiv ℝ f u a := fun a ↦
      (hf2.fderiv_right (le_of_eq one_add_one_eq_two)).clm_apply contDiff_const
    have hdper : ∀ a, ∀ v ∈ latticeOf (stdBasis d), ∀ x,
        fderiv ℝ f (x + v) a = fderiv ℝ f x a := by
      intro a v hv x
      rw [← fderiv_comp_add_right]
      simp only [hper v hv]
    have hvanish : ∀ m, m ∉ sphereFrequencies d N → c m = 0 := by
      intro m hm
      have hparts : ∀ i, ∫ u, fderiv ℝ (fun u ↦ fderiv ℝ f u (e i)) u (e i) *
            character (-intVec m) u ∂μ = -(4 * π ^ 2) * (m i : ℂ) ^ 2 * c m := by
        intro i
        have hi : inner ℝ (e i) (intVec m) = (m i : ℝ) := by
          rw [EuclideanSpace.basisFun_inner]
          rfl
        rw [integral_fderiv_mul_character (hdf _) (hdper _),
          integral_fderiv_mul_character hf1 hper, hi]
        simp only [hc, Complex.ofReal_intCast]
        linear_combination (4 * π ^ 2 * (m i : ℂ) ^ 2 *
          ∫ u, f u * character (-intVec m) u ∂μ) * Complex.I_sq
      have hlap : ∀ u, Laplacian.laplacian f u =
          ∑ i, fderiv ℝ (fun u ↦ fderiv ℝ f u (e i)) u (e i) := by
        intro u
        rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hd : DifferentiableAt ℝ (fderiv ℝ f) u :=
          (hf2.fderiv_right (m := 1) (le_of_eq one_add_one_eq_two)).differentiable
            one_ne_zero u
        rw [iteratedFDeriv_two_apply, fderiv_clm_apply hd (differentiableAt_const _)]
        simp
      have hsum : ∫ u, Laplacian.laplacian f u * character (-intVec m) u ∂μ =
          -(4 * π ^ 2) * (∑ i, (m i : ℂ) ^ 2) * c m := by
        simp only [hlap, Finset.sum_mul]
        rw [integral_finsetSum]
        · simp only [hparts, Finset.mul_sum, Finset.sum_mul]
        · exact fun i _ ↦ integrable_torusMeasure_of_continuous
            ((((hdf _).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
              (contDiff_character _ (k := 0)).continuous)
      have hleft : ∫ u, Laplacian.laplacian f u * character (-intVec m) u ∂μ =
          -(4 * π ^ 2) * N * c m := by
        rw [hc, ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun u ↦ by simp only [hΔ]; ring)
      have h0 : (4 * π ^ 2 : ℂ) * ((∑ i, (m i : ℂ) ^ 2) - N) * c m = 0 := by
        linear_combination hsum - hleft
      have hne : (∑ i, (m i : ℂ) ^ 2) - N ≠ 0 := by
        rw [sub_ne_zero]
        intro h
        exact hm (mem_sphereFrequencies.2 (by exact_mod_cast h))
      have hpi : (4 * π ^ 2 : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero]
      exact (mul_eq_zero.1 h0).resolve_left (mul_ne_zero hpi hne)
    have hg : (fun u ↦ f u - ∑ n ∈ sphereFrequencies d N, c n * character (intVec n) u) = 0 := by
      have hchar : ∀ n m : Fin d → ℤ, Integrable
          (fun u ↦ c n * (character (intVec n) u * character (-intVec m) u)) μ := fun n m ↦
        (integrable_torusMeasure_of_continuous
          ((contDiff_character _ (k := 0)).continuous.mul
            (contDiff_character _ (k := 0)).continuous)).const_mul _
      refine eq_zero_of_integral_mul_character (hf1.continuous.sub (continuous_finsetSum _
        fun n _ ↦ continuous_const.mul (contDiff_character _ (k := 0)).continuous))
        (fun v hv x ↦ ?_) fun m ↦ ?_
      · simp only [hper v hv, character_periodic _ v hv]
      · simp only [sub_mul, Finset.sum_mul, mul_assoc]
        rw [integral_sub, integral_finsetSum _ fun n _ ↦ hchar n m]
        · simp only [integral_const_mul, μ, integral_character_mul_character_neg, mul_ite,
            mul_one, mul_zero, Finset.sum_ite_eq']
          split_ifs with hm
          · exact sub_self _
          · rw [sub_zero]
            exact hvanish m hm
        · exact integrable_torusMeasure_of_continuous
            (hf1.continuous.mul (contDiff_character _ (k := 0)).continuous)
        · exact integrable_finsetSum _ fun n _ ↦ hchar n m
    have hfsum : f = ∑ n ∈ sphereFrequencies d N, c n • character (intVec n) := by
      funext u
      rw [Finset.sum_apply]
      exact sub_eq_zero.1 (congrFun hg u)
    rw [hfsum]
    exact Submodule.sum_mem _ fun n hn ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_image_of_mem _ hn))

/-- The characters `e^{2πi⟨u, λ⟩}`, `λ ∈ ℤ^d`, are linearly independent. -/
theorem linearIndependent_exp (d : ℕ) :
    LinearIndependent ℂ fun (n : Fin d → ℤ) (u : Euc d) ↦
      Complex.exp (2 * π * Complex.I * (inner ℝ u (intVec n) : ℝ)) := by
  change LinearIndependent ℂ fun n : Fin d → ℤ ↦ character (intVec n)
  refine linearIndependent_iff'.2 fun s g hg m hm ↦ ?_
  have h : ∀ u, ∑ n ∈ s, g n * (character (intVec n) u * character (-intVec m) u) = 0 := by
    intro u
    have := congrFun hg u
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simp only [← mul_assoc, ← Finset.sum_mul, this, zero_mul]
  have hi := integral_congr_ae (μ := torusMeasure (stdBasis d)) (.of_forall h)
  rw [integral_finsetSum _ fun n _ ↦ ?_] at hi
  · simpa [integral_const_mul, integral_character_mul_character_neg, hm] using hi
  · exact (integrable_torusMeasure_of_continuous
      ((contDiff_character _ (k := 0)).continuous.mul
        (contDiff_character _ (k := 0)).continuous)).const_mul _

/-- The eigenspace of eigenvalue `-4π² N` has dimension `r_d(N)`. -/
theorem finrank_span_exp (d N : ℕ) :
    Module.finrank ℂ (Submodule.span ℂ ((fun (n : Fin d → ℤ) (u : Euc d) ↦
        Complex.exp (2 * π * Complex.I * (inner ℝ u (intVec n) : ℝ))) '' sphereFrequencies d N)) =
      (sphereFrequencies d N).card := by
  have h := finrank_span_eq_card ((linearIndependent_exp d).comp
    (Subtype.val : sphereFrequencies d N → Fin d → ℤ) Subtype.val_injective)
  rw [Set.range_comp, Subtype.range_coe_subtype, Finset.setOfPred_mem, Fintype.card_coe] at h
  exact h

end PeriodicRiesz
