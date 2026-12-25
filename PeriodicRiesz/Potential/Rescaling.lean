/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Potential.Epstein

/-!
# The periodic Riesz potential of a multiple of a lattice and of a sublattice

The function `F_{s,Λ} - 2π^{d/2} |Λ|⁻¹ / (Γ(s/2) (d - s))` is the analytic continuation of
`ζ_Λ(s; x) = ∑_{v ∈ Λ} |x + v|^{-s}`, so the identities of these sums hold for `s ≠ d`:

* `re_periodicRiesz_smul`: the homogeneity, `ζ_{cΛ}(s; c x) = c^{-s} ζ_Λ(s; x)`;
* `epsteinZeta_smul`: `ζ_{cΛ}(s) = c^{-s} ζ_Λ(s)`;
* `periodicRiesz_eq_sum`: `F_{s,Λ}(x) = ∑_i F_{s,Λ'}(x + ρ_i)` for a sublattice `Λ'` of `Λ` and
  representatives `ρ_i` of `Λ / Λ'`.

This is step 0 of `blueprint/M09_SecondOrder.md`.
-/

public section

open MeasureTheory Metric Set Filter Module Topology
open scoped Real

namespace PeriodicRiesz

variable {d : ℕ}

/-! ### Covolumes -/

theorem map_mem_latticeOf_map (b : Basis (Fin d) ℝ (Euc d)) (A : Euc d ≃ₗ[ℝ] Euc d) (x : Euc d) :
    A x ∈ latticeOf (b.map A) ↔ x ∈ latticeOf b := by
  rw [(b.map A).mem_span_iff_repr_mem ℤ, b.mem_span_iff_repr_mem ℤ]
  simp

theorem latticeOf_eq_map {b b' : Basis (Fin d) ℝ (Euc d)} (A : Euc d ≃ₗ[ℝ] Euc d)
    (hA : ∀ x, A x ∈ latticeOf b' ↔ x ∈ latticeOf b) : latticeOf b' = latticeOf (b.map A) := by
  ext y
  rw [← A.apply_symm_apply y, hA, map_mem_latticeOf_map]

/-- `|c Λ| = c^d |Λ|`. -/
theorem covolume_smul {b b' : Basis (Fin d) ℝ (Euc d)} {c : ℝ} (hc : 0 < c)
    (h : ∀ x, c • x ∈ latticeOf b' ↔ x ∈ latticeOf b) :
    ZLattice.covolume (latticeOf b') = c ^ d * ZLattice.covolume (latticeOf b) := by
  have h1 : ZLattice.covolume (latticeOf b') =
      ZLattice.covolume (latticeOf (b.map (LinearEquiv.smulOfNeZero ℝ (Euc d) c hc.ne'))) := by
    congr 1
    exact latticeOf_eq_map (LinearEquiv.smulOfNeZero ℝ (Euc d) c hc.ne') h
  have h2 : (Matrix.of fun i j ↦ (b.map (LinearEquiv.smulOfNeZero ℝ (Euc d) c hc.ne')) j i) =
      c • Matrix.of fun i j ↦ b j i := by
    ext i j
    simp
  rw [h1, covolume_latticeOf, covolume_latticeOf, h2, Matrix.det_smul, abs_mul, Fintype.card_fin,
    abs_of_pos (pow_pos hc d)]

/-! ### Analytic continuation -/

/-- The term `2π^{d/2} |Λ|⁻¹ / (Γ(s/2) (d - s))` for complex `s`. -/
@[expose] noncomputable def meanTerm (Λ : Submodule ℤ (Euc d)) (s : ℂ) : ℂ :=
  2 * (π : ℂ) ^ ((d : ℂ) / 2) * ((ZLattice.covolume Λ : ℝ) : ℂ)⁻¹ /
    (Complex.Gamma (s / 2) * (d - s))

theorem meanTerm_ofReal (Λ : Submodule ℤ (Euc d)) (s : ℝ) : meanTerm Λ s = meanConst Λ s := by
  have h2 : (π : ℂ) ^ ((d : ℂ) / 2) = ((π ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow Real.pi_pos.le]
    push_cast
    rfl
  have h3 : Complex.Gamma ((s : ℂ) / 2) = (Real.Gamma (s / 2) : ℂ) := by
    rw [← Complex.Gamma_ofReal]
    push_cast
    rfl
  rw [meanTerm, h2, h3, meanConst]
  push_cast
  ring

/-- Two functions holomorphic on `ℂ \ {d}` and equal for `Re s > d` are equal. -/
private lemma eq_of_eq_of_re_gt {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f {(d : ℂ)}ᶜ)
    (hg : DifferentiableOn ℂ g {(d : ℂ)}ᶜ) (h : ∀ z : ℂ, (d : ℝ) < z.re → f z = g z) {s : ℂ}
    (hs : s ≠ d) : f s = g s := by
  have hconn : IsPreconnected ({(d : ℂ)}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) _).isPreconnected
  have hhalf : ∀ᶠ z : ℂ in 𝓝 ((d : ℂ) + 1), (d : ℝ) < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  exact (hf.analyticOnNhd isOpen_compl_singleton).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd isOpen_compl_singleton) hconn
    (show (d : ℂ) + 1 ∈ ({(d : ℂ)}ᶜ : Set ℂ) by simp) (hhalf.mono h) hs

variable (Λ : Submodule ℤ (Euc d))

private lemma differentiableOn_meanTerm : DifferentiableOn ℂ (meanTerm Λ) {(d : ℂ)}ᶜ := by
  have hpole : DifferentiableOn ℂ (fun s : ℂ ↦ ((d : ℂ) - s)⁻¹) {(d : ℂ)}ᶜ :=
    (differentiableOn_id.const_sub _).inv fun z hz ↦ sub_ne_zero.mpr (Ne.symm hz)
  refine ((differentiable_one_div_Gamma_half.differentiableOn.mul hpole).const_mul
    (2 * (π : ℂ) ^ ((d : ℂ) / 2) * ((ZLattice.covolume Λ : ℝ) : ℂ)⁻¹)).congr fun s _ ↦ ?_
  simp only [meanTerm, div_eq_mul_inv, mul_inv, Pi.mul_apply]

variable [DiscreteTopology Λ] [IsZLattice ℝ Λ]

private lemma differentiableOn_sub_meanTerm {x : Euc d} (hx : x ∉ Λ) :
    DifferentiableOn ℂ (fun s ↦ periodicRiesz Λ s x - meanTerm Λ s) {(d : ℂ)}ᶜ :=
  (differentiable_periodicRiesz Λ hx).differentiableOn.sub (differentiableOn_meanTerm Λ)

private lemma periodicRiesz_sub_meanTerm {x : Euc d} (hx : x ∉ Λ) {s : ℂ} (hs : (d : ℝ) < s.re) :
    periodicRiesz Λ s x - meanTerm Λ s = epsteinHurwitz Λ s x := by
  rw [periodicRiesz_eq_epsteinHurwitz_add Λ hs hx, meanTerm, add_sub_cancel_right]

private lemma ofReal_norm_smul_cpow {c : ℝ} (hc : 0 < c) (x : Euc d) (s : ℂ) :
    ((‖c • x‖ : ℝ) : ℂ) ^ (-s) = (c : ℂ) ^ (-s) * ((‖x‖ : ℝ) : ℂ) ^ (-s) := by
  rw [norm_smul, Real.norm_of_nonneg hc.le, Complex.ofReal_mul,
    Complex.ofReal_mul_cpow hc.le]

variable {Λ} {Λ' : Submodule ℤ (Euc d)} [DiscreteTopology Λ'] [IsZLattice ℝ Λ']

/-! ### Homogeneity -/

private lemma periodicRiesz_smul {c : ℝ} (hc : 0 < c) (h : ∀ x, c • x ∈ Λ' ↔ x ∈ Λ) {x : Euc d}
    (hx : x ∉ Λ) {s : ℂ} (hs : s ≠ d) : periodicRiesz Λ' s (c • x) - meanTerm Λ' s =
      (c : ℂ) ^ (-s) * (periodicRiesz Λ s x - meanTerm Λ s) := by
  have hx' : c • x ∉ Λ' := fun h' ↦ hx ((h x).1 h')
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  refine eq_of_eq_of_re_gt (differentiableOn_sub_meanTerm Λ' hx')
    ((differentiable_id.neg.const_cpow (.inl hc0)).differentiableOn.mul
      (differentiableOn_sub_meanTerm Λ hx)) (fun z hz ↦ ?_) hs
  change _ = (c : ℂ) ^ (-z) * (periodicRiesz Λ z x - meanTerm Λ z)
  rw [periodicRiesz_sub_meanTerm Λ' hx' hz, periodicRiesz_sub_meanTerm Λ hx hz, epsteinHurwitz,
    epsteinHurwitz, ← tsum_mul_left]
  let e : Λ ≃ Λ' := ((LinearEquiv.smulOfNeZero ℝ (Euc d) c hc.ne').toEquiv).subtypeEquiv
    fun x ↦ (h x).symm
  rw [← e.tsum_eq]
  refine tsum_congr fun v ↦ ?_
  change ((‖c • x + c • (v : Euc d)‖ : ℝ) : ℂ) ^ (-z) = _
  rw [← smul_add, ofReal_norm_smul_cpow hc]

/-- `ζ_{cΛ}(s; c x) = c^{-s} ζ_Λ(s; x)`, written with `F_{s,Λ}`. -/
theorem re_periodicRiesz_smul {c : ℝ} (hc : 0 < c) (h : ∀ x, c • x ∈ Λ' ↔ x ∈ Λ) {x : Euc d}
    (hx : x ∉ Λ) {s : ℝ} (hs : s ≠ d) : (periodicRiesz Λ' s (c • x)).re =
      c ^ (-s) * ((periodicRiesz Λ s x).re - meanConst Λ s) + meanConst Λ' s := by
  have h1 := periodicRiesz_smul hc h hx (s := s) (by exact_mod_cast hs)
  have h2 : (c : ℂ) ^ (-(s : ℂ)) = ((c ^ (-s) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hc.le, Complex.ofReal_neg]
  rw [meanTerm_ofReal, meanTerm_ofReal, h2] at h1
  have h3 := congrArg Complex.re h1
  rw [Complex.re_ofReal_mul, Complex.sub_re, Complex.sub_re, Complex.ofReal_re,
    Complex.ofReal_re] at h3
  linarith

/-- `ζ_{cΛ}(s) = c^{-s} ζ_Λ(s)`. -/
theorem epsteinZeta_smul {c : ℝ} (hc : 0 < c) (h : ∀ x, c • x ∈ Λ' ↔ x ∈ Λ) {s : ℂ}
    (hs : s ≠ d) : epsteinZeta Λ' s = (c : ℂ) ^ (-s) * epsteinZeta Λ s := by
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  refine eq_of_eq_of_re_gt (differentiableOn_epsteinZeta Λ')
    ((differentiable_id.neg.const_cpow (.inl hc0)).differentiableOn.mul
      (differentiableOn_epsteinZeta Λ)) (fun z hz ↦ ?_) hs
  change _ = (c : ℂ) ^ (-z) * epsteinZeta Λ z
  rw [epsteinZeta_eq_tsum Λ' hz, epsteinZeta_eq_tsum Λ hz, ← tsum_mul_left]
  let e₀ : Λ ≃ Λ' := ((LinearEquiv.smulOfNeZero ℝ (Euc d) c hc.ne').toEquiv).subtypeEquiv
    fun x ↦ (h x).symm
  have he₀ : ∀ v : Λ, ((e₀ v : Λ') : Euc d) = c • (v : Euc d) := fun _ ↦ rfl
  let e : {v : Λ // v ≠ 0} ≃ {v : Λ' // v ≠ 0} := e₀.subtypeEquiv fun v ↦ by
    rw [ne_eq, ne_eq, ← Subtype.coe_inj, ← Subtype.coe_inj, he₀, ZeroMemClass.coe_zero,
      ZeroMemClass.coe_zero, smul_eq_zero_iff_right hc.ne']
  rw [← e.tsum_eq]
  exact tsum_congr fun v ↦ ofReal_norm_smul_cpow hc _ z

/-! ### Sublattices -/

section Sublattice

variable {N : ℕ} {ρ : Fin N → Euc d}

/-- `|Λ'| = N |Λ|` if `Λ'` has index `N` in `Λ`. -/
theorem covolume_eq_mul (hle : Λ' ≤ Λ) (hρ : ∀ i, ρ i ∈ Λ)
    (hinj : ∀ i j, i ≠ j → ρ i - ρ j ∉ Λ') (hsurj : ∀ y ∈ Λ, ∃ i, y - ρ i ∈ Λ') :
    ZLattice.covolume Λ' = N * ZLattice.covolume Λ := by
  have h := ZLattice.covolume_div_covolume_eq_relIndex' Λ' Λ hle
  have hN : Λ'.toAddSubgroup.relIndex Λ.toAddSubgroup = N := by
    rw [AddSubgroup.relIndex, AddSubgroup.index, ← Nat.card_fin N]
    symm
    refine Nat.card_congr (.ofBijective (fun i ↦ QuotientAddGroup.mk ⟨ρ i, hρ i⟩) ⟨?_, ?_⟩)
    · intro i j hij
      by_contra hne
      refine hinj j i (Ne.symm hne) ?_
      have h1 := QuotientAddGroup.eq.1 hij
      rw [AddSubgroup.mem_addSubgroupOf] at h1
      simpa [sub_eq_neg_add] using h1
    · intro q
      obtain ⟨⟨y, hy⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
      obtain ⟨i, hi⟩ := hsurj y hy
      refine ⟨i, QuotientAddGroup.eq.2 ?_⟩
      rw [AddSubgroup.mem_addSubgroupOf]
      simpa [sub_eq_neg_add] using hi
  rw [hN] at h
  exact (div_eq_iff (ZLattice.covolume_pos Λ).ne').1 h

/-- `F_{s,Λ}(x) = ∑_i F_{s,Λ'}(x + ρ_i)`, where the `ρ_i` represent the classes of `Λ / Λ'`. -/
theorem periodicRiesz_eq_sum (hle : Λ' ≤ Λ) (hρ : ∀ i, ρ i ∈ Λ)
    (hinj : ∀ i j, i ≠ j → ρ i - ρ j ∉ Λ') (hsurj : ∀ y ∈ Λ, ∃ i, y - ρ i ∈ Λ') {x : Euc d}
    (hx : x ∉ Λ) {s : ℂ} (hs : s ≠ d) :
    periodicRiesz Λ s x = ∑ i, periodicRiesz Λ' s (x + ρ i) := by
  have hx' : ∀ i, x + ρ i ∉ Λ' := fun i h ↦ hx (by simpa using sub_mem (hle h) (hρ i))
  have hV := covolume_eq_mul hle hρ hinj hsurj
  have hN : (N : ℂ) ≠ 0 := by
    intro h
    have h1 : N = 0 := by exact_mod_cast h
    have h2 := ZLattice.covolume_pos Λ'
    rw [hV, h1] at h2
    simp at h2
  have hmean : ∀ z, ∑ _ : Fin N, meanTerm Λ' z = meanTerm Λ z := fun z ↦ by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, meanTerm, meanTerm, hV]
    push_cast
    rw [mul_inv]
    field_simp
  have key : periodicRiesz Λ s x - meanTerm Λ s =
      ∑ i, (periodicRiesz Λ' s (x + ρ i) - meanTerm Λ' s) := by
    refine eq_of_eq_of_re_gt (f := fun s ↦ periodicRiesz Λ s x - meanTerm Λ s)
      (g := fun s ↦ ∑ i, (periodicRiesz Λ' s (x + ρ i) - meanTerm Λ' s))
      (differentiableOn_sub_meanTerm Λ hx)
      (.fun_sum fun i _ ↦ differentiableOn_sub_meanTerm Λ' (hx' i)) (fun z hz ↦ ?_) hs
    rw [periodicRiesz_sub_meanTerm Λ hx hz,
      Finset.sum_congr rfl fun i _ ↦ periodicRiesz_sub_meanTerm Λ' (hx' i) hz]
    -- the bijection `(i, v) ↦ ρ_i + v`
    let g : Fin N × Λ' → Λ := fun p ↦ ⟨ρ p.1 + p.2, add_mem (hρ _) (hle p.2.property)⟩
    have hg : Function.Bijective g := by
      refine ⟨fun p q hpq ↦ ?_, fun y ↦ ?_⟩
      · have h1 : ρ p.1 + (p.2 : Euc d) = ρ q.1 + q.2 := congrArg Subtype.val hpq
        have h2 : p.1 = q.1 := by
          by_contra hne
          refine hinj _ _ hne ?_
          rw [sub_eq_sub_iff_add_eq_add.2 (h1.trans (add_comm _ _)) |>.trans rfl]
          exact sub_mem q.2.property p.2.property
        rw [h2] at h1
        exact Prod.ext h2 (Subtype.ext (add_left_cancel h1))
      · obtain ⟨i, hi⟩ := hsurj y y.property
        exact ⟨(i, ⟨_, hi⟩), Subtype.ext (add_sub_cancel _ _)⟩
    have hsum : Summable fun p : Fin N × Λ' ↦ ((‖x + g p‖ : ℝ) : ℂ) ^ (-z) :=
      (Equiv.ofBijective g hg).summable_iff.2 (summable_norm_epsteinHurwitz Λ hz x).of_norm
    rw [epsteinHurwitz, ← (Equiv.ofBijective g hg).tsum_eq]
    refine (Summable.tsum_prod hsum).trans ((tsum_fintype _).trans ?_)
    refine Finset.sum_congr rfl fun i _ ↦ tsum_congr fun v ↦ ?_
    change ((‖x + (ρ i + v)‖ : ℝ) : ℂ) ^ (-z) = _
    rw [add_assoc]
  rw [Finset.sum_sub_distrib, hmean] at key
  exact sub_left_injective key

end Sublattice

end PeriodicRiesz
