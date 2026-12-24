/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Potential.Basic
import PeriodicRiesz.Potential.DivisionPoints
import PeriodicRiesz.Potential.ShortVector
import TauCeti.Algebra.Module.ZLattice.Summable

/-!
# The Epstein zeta function

The properties of `ζ_Λ(s) = ∑_{v ∈ Λ \ {0}} |v|^{-s}` stated in Section 1.3 and Remark 2: analytic
continuation, value at `0`, residue at `d`, the relation with the periodic Riesz potential on the
points of `m⁻¹ Λ`, and the positivity result of Terras.

## Implementation notes

* NOTEBOOK: the residue of `ζ_Λ` at `d` is `ω_{d-1} / |Λ|`; the paper omits the factor `|Λ|⁻¹`,
  which is right only if `|Λ| = 1`.
* `epsteinZeta_zero` does not use the lattice instances (with the junk values every series vanishes
  at `s = 0`). The statement is frozen, so they are kept and the section-variable linter reports
  them.
-/

public section

open MeasureTheory Metric Set Filter Module Topology
open scoped ENNReal Real

namespace PeriodicRiesz

variable {d : ℕ} (Λ : Submodule ℤ (Euc d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

omit [IsZLattice ℝ Λ] in
private lemma summable_exp_nonzero :
    Summable fun v : {v : Λ // v ≠ 0} ↦ Real.exp (-(‖(v : Euc d)‖ ^ 2) / 2) := by
  have h : Summable fun v : Λ ↦ Real.exp (-(‖(v : Euc d)‖ ^ 2) / 2) := by
    refine (ZLattice.summable_exp_neg_mul_norm_add_sq Λ (c := 1 / 2) (by norm_num) 0).congr
      fun v ↦ ?_
    rw [zero_add]
    congr 1
    ring
  exact h.comp_injective Subtype.val_injective

private lemma norm_coe_ne_zero {L : Submodule ℤ (Euc d)} (v : {v : L // v ≠ 0}) :
    ‖((v : L) : Euc d)‖ ≠ 0 := by
  rw [Ne, norm_eq_zero, ZeroMemClass.coe_eq_zero]
  exact v.property

/-- `ζ_Λ(s) = ∑_{v ∈ Λ \ {0}} |v|^{-s}` for `Re s > d`. -/
theorem epsteinZeta_eq_tsum {s : ℂ} (hs : (d : ℝ) < s.re) :
    epsteinZeta Λ s = ∑' v : {v : Λ // v ≠ 0}, ((‖(v : Euc d)‖ : ℝ) : ℂ) ^ (-s) := by
  have hσ : 0 < s.re := (Nat.cast_nonneg d).trans_lt hs
  obtain ⟨g, hg⟩ : ∃ g : Λ → ℂ, ∀ v : Λ, g v =
      ∫ t in Ioc (0 : ℝ) 1, (Real.exp (-(‖(v : Euc d)‖ ^ 2 * t)) : ℂ) *
        ((t : ℂ) ^ (s / 2 - 1) / Complex.Gamma (s / 2)) := ⟨_, fun _ ↦ rfl⟩
  have hzeta : Summable fun v : {v : Λ // v ≠ 0} ↦
      ((‖((v : Λ) : Euc d)‖ : ℝ) : ℂ) ^ (-s) := by
    have h : Summable fun v : Λ ↦ ((‖(v : Euc d)‖ : ℝ) : ℂ) ^ (-s) :=
      (summable_norm_epsteinHurwitz Λ hs 0).of_norm.congr fun v ↦ by rw [zero_add]
    exact h.comp_injective Subtype.val_injective
  have hnear : Summable fun v : {v : Λ // v ≠ 0} ↦ nearTerm s ‖((v : Λ) : Euc d)‖ :=
    (summable_norm_nearTerm_of_summable (summable_exp_nonzero Λ) s).of_norm
  have hsplit : ∀ v : {v : Λ // v ≠ 0}, ((‖((v : Λ) : Euc d)‖ : ℝ) : ℂ) ^ (-s) =
      nearTerm s ‖((v : Λ) : Euc d)‖ + g v := fun v ↦ by
    rw [hg]
    exact cpow_neg_eq_nearTerm_add
      (lt_of_le_of_ne (norm_nonneg _) (norm_coe_ne_zero v).symm) hσ
  have hfar : Summable fun v : {v : Λ // v ≠ 0} ↦ g v :=
    (hzeta.sub hnear).congr fun v ↦ by rw [hsplit v, add_sub_cancel_left]
  have hg0 : g 0 = (Complex.Gamma (s / 2 + 1))⁻¹ := by
    rw [hg, ← integral_Ioc_cpow_div_Gamma hσ]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    simp only [ZeroMemClass.coe_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul]
  -- the sum over all of `Λ` is given by Poisson summation
  have hall : Summable g := by
    refine (Finset.summable_compl_iff ({0} : Finset Λ)).1 ?_
    have h : Summable fun v : {v : Λ // v ≠ (0 : Λ)} ↦ g v := hfar
    refine (h.comp_injective (i := fun w : {v : Λ // v ∉ ({0} : Finset Λ)} ↦
      (⟨w.val, fun h0 ↦ w.property (Finset.mem_singleton.2 h0)⟩ : {v : Λ // v ≠ (0 : Λ)}))
      fun a b hab ↦ ?_).congr fun w ↦ rfl
    exact Subtype.ext (congrArg (fun u : {v : Λ // v ≠ (0 : Λ)} ↦ u.val) hab)
  have htot : ∑' v : Λ, g v = ((ZLattice.covolume Λ : ℝ) : ℂ)⁻¹ *
      (∑' w : {w : dualLattice Λ // w ≠ 0}, farTerm d s ‖((w : dualLattice Λ) : Euc d)‖) +
      2 * (π : ℂ) ^ ((d : ℂ) / 2) * ((ZLattice.covolume Λ : ℝ) : ℂ)⁻¹ /
        (Complex.Gamma (s / 2) * (s - d)) := by
    have h := tsum_integral_Ioc_exp_eq Λ hs 0
    simp only [zero_add, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      one_mul] at h
    rw [← h]
    exact tsum_congr hg
  have hsum : g 0 + ∑' v : {v : Λ // v ≠ 0}, g v = ∑' v : Λ, g v := by
    rw [hall.tsum_eq_add_tsum_ite 0]
    congr 1
    have h := tsum_subtype_eq_of_support_subset (f := fun v : Λ ↦ if v = 0 then 0 else g v)
      (s := {v : Λ | v ≠ 0}) fun v hv h0 ↦ hv (ite_eq_left h0)
    rw [← h]
    exact tsum_congr fun v ↦ (ite_eq_right v.property).symm
  rw [hg0] at hsum
  rw [tsum_congr hsplit, hnear.tsum_add hfar, eq_sub_of_add_eq' hsum, htot, epsteinZeta,
    show (s : ℂ) - d = -(d - s) by ring, mul_neg, div_neg]
  ring

/-- The Epstein zeta function is holomorphic in `ℂ \ {d}`. -/
theorem differentiableOn_epsteinZeta : DifferentiableOn ℂ (epsteinZeta Λ) {(d : ℂ)}ᶜ := by
  have h1 : Differentiable ℂ fun s ↦ ∑' v : {v : Λ // v ≠ 0}, nearTerm s ‖(v : Euc d)‖ :=
    differentiable_tsum_nearTerm norm_coe_ne_zero (summable_exp_nonzero Λ)
  have h2 : Differentiable ℂ fun s ↦
      ∑' w : {w : dualLattice Λ // w ≠ 0}, farTerm d s ‖(w : Euc d)‖ := by
    have h := differentiable_tsum_mul_farTerm d (c := fun _ ↦ 1) (fun _ ↦ norm_one.le)
      norm_coe_ne_zero (summable_exp_nonzero (dualLattice Λ))
    simpa only [one_mul] using h
  have h3 : Differentiable ℂ fun s : ℂ ↦ (Complex.Gamma (s / 2 + 1))⁻¹ :=
    Complex.differentiable_one_div_Gamma.comp ((differentiable_id.div_const 2).add_const 1)
  have h4 : Differentiable ℂ fun s : ℂ ↦ (Complex.Gamma (s / 2))⁻¹ :=
    Complex.differentiable_one_div_Gamma.comp (differentiable_id.div_const 2)
  intro s hs
  have hds : (d : ℂ) - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  refine DifferentiableAt.differentiableWithinAt ?_
  refine (((h1 s).add ((h2 s).const_mul _)).sub (h3 s)).sub ?_
  have h5 : DifferentiableAt ℂ (fun s : ℂ ↦ 2 * (π : ℂ) ^ ((d : ℂ) / 2) *
      ((ZLattice.covolume Λ : ℝ) : ℂ)⁻¹ * (Complex.Gamma (s / 2))⁻¹ * ((d : ℂ) - s)⁻¹) s :=
    ((h4 s).const_mul _).mul (((differentiableAt_const _).sub differentiableAt_id).inv hds)
  refine h5.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
  simp only [div_eq_mul_inv, mul_inv, mul_assoc]

omit [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
/-- `ζ_Λ(0) = -1`. -/
theorem epsteinZeta_zero : epsteinZeta Λ 0 = -1 := by
  have h1 : ∀ r : ℝ, nearTerm 0 r = 0 := fun r ↦ by
    simp [nearTerm, Complex.Gamma_zero]
  have h2 : ∀ r : ℝ, farTerm d 0 r = 0 := fun r ↦ by
    simp [farTerm, Complex.Gamma_zero]
  simp [epsteinZeta, h1, h2, Complex.Gamma_zero]

/-- The residue of `ζ_Λ` at `d` is `2π^{d/2} / (Γ(d/2) |Λ|) = ω_{d-1} / |Λ|`. -/
theorem tendsto_sub_mul_epsteinZeta (hd : 0 < d) :
    Tendsto (fun s : ℂ ↦ (s - d) * epsteinZeta Λ s) (𝓝[≠] (d : ℂ))
      (𝓝 ((sphereArea d * (ZLattice.covolume Λ)⁻¹ : ℝ) : ℂ)) := by
  set c : ℂ := 2 * (π : ℂ) ^ ((d : ℂ) / 2) * ((ZLattice.covolume Λ : ℝ) : ℂ)⁻¹ with hc
  -- the part of `ζ_Λ` that is holomorphic at `d`
  set g : ℂ → ℂ := fun s ↦ epsteinZeta Λ s + c / (Complex.Gamma (s / 2) * (d - s)) with hg
  have hgc : ContinuousAt g d := by
    have h1 : Differentiable ℂ fun s ↦ ∑' v : {v : Λ // v ≠ 0}, nearTerm s ‖(v : Euc d)‖ :=
      differentiable_tsum_nearTerm norm_coe_ne_zero (summable_exp_nonzero Λ)
    have h2 : Differentiable ℂ fun s ↦
        ∑' w : {w : dualLattice Λ // w ≠ 0}, farTerm d s ‖(w : Euc d)‖ := by
      have h := differentiable_tsum_mul_farTerm d (c := fun _ ↦ 1) (fun _ ↦ norm_one.le)
        norm_coe_ne_zero (summable_exp_nonzero (dualLattice Λ))
      simpa only [one_mul] using h
    have h3 : Differentiable ℂ fun s : ℂ ↦ (Complex.Gamma (s / 2 + 1))⁻¹ :=
      Complex.differentiable_one_div_Gamma.comp ((differentiable_id.div_const 2).add_const 1)
    have h : g = fun s ↦ ∑' v : {v : Λ // v ≠ 0}, nearTerm s ‖(v : Euc d)‖ +
        ((ZLattice.covolume Λ : ℝ) : ℂ)⁻¹ *
          ∑' w : {w : dualLattice Λ // w ≠ 0}, farTerm d s ‖(w : Euc d)‖ -
        (Complex.Gamma (s / 2 + 1))⁻¹ := by
      funext s
      simp only [hg, hc, epsteinZeta, sub_add_cancel]
    rw [h]
    exact ((h1.add (h2.const_mul _)).sub h3).continuous.continuousAt
  have hG : ContinuousAt (fun s : ℂ ↦ (Complex.Gamma (s / 2))⁻¹) d :=
    (Complex.differentiable_one_div_Gamma.comp
      (differentiable_id.div_const 2)).continuous.continuousAt
  have hlim : Tendsto (fun s : ℂ ↦ (s - d) * g s + c * (Complex.Gamma (s / 2))⁻¹) (𝓝[≠] (d : ℂ))
      (𝓝 (((d : ℂ) - d) * g d + c * (Complex.Gamma ((d : ℂ) / 2))⁻¹)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact (((continuousAt_id.sub continuousAt_const).mul hgc).add
      (continuousAt_const.mul hG)).tendsto
  have hval : ((d : ℂ) - d) * g d + c * (Complex.Gamma ((d : ℂ) / 2))⁻¹ =
      ((sphereArea d * (ZLattice.covolume Λ)⁻¹ : ℝ) : ℂ) := by
    have hd2 : (d : ℝ) / 2 ≠ 0 := by positivity
    have hGr : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hsphere : sphereArea d = 2 * π ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := by
      rw [sphereArea, Real.Gamma_add_one hd2]
      field_simp
    have hcast : (d : ℂ) / 2 = (((d : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [sub_self, zero_mul, zero_add, hsphere, hc, hcast, Complex.Gamma_ofReal]
    push_cast [Complex.ofReal_cpow Real.pi_pos.le]
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hsd : s - d ≠ 0 := sub_ne_zero.2 hs
  have hds : (d : ℂ) - s = -(s - d) := by ring
  simp only [hg]
  rw [hds, mul_neg, div_neg, ← sub_eq_add_neg, mul_sub, div_eq_mul_inv, mul_inv]
  field_simp
  ring

/-- For real `s` the values of `ζ_Λ` are real. -/
theorem epsteinZeta_im (s : ℝ) : (epsteinZeta Λ s).im = 0 := by
  have h1 : (∑' v : {v : Λ // v ≠ 0}, nearTerm s ‖(v : Euc d)‖).im = 0 := by
    rw [Complex.im_tsum
      (summable_norm_nearTerm_of_summable (summable_exp_nonzero Λ) s).of_norm]
    simp [nearTerm_im]
  have h2 : (∑' w : {w : dualLattice Λ // w ≠ 0}, farTerm d s ‖(w : Euc d)‖).im = 0 := by
    rw [Complex.im_tsum (summable_norm_farTerm Λ s).of_norm]
    simp [farTerm_im]
  have h3 : (Complex.Gamma ((s : ℂ) / 2 + 1))⁻¹ = (((Real.Gamma (s / 2 + 1))⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv, ← Complex.Gamma_ofReal]
    push_cast
    rfl
  have h4 : 2 * (π : ℂ) ^ ((d : ℂ) / 2) * ((ZLattice.covolume Λ : ℝ) : ℂ)⁻¹ /
      (Complex.Gamma ((s : ℂ) / 2) * (d - s)) =
      ((2 * π ^ ((d : ℝ) / 2) * (ZLattice.covolume Λ)⁻¹ /
        (Real.Gamma (s / 2) * (d - s)) : ℝ) : ℂ) := by
    rw [show (s : ℂ) / 2 = ((s / 2 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]
    push_cast [Complex.ofReal_cpow Real.pi_pos.le]
    rfl
  rw [epsteinZeta, h3, h4, ← Complex.ofReal_inv, Complex.sub_im, Complex.sub_im, Complex.add_im,
    Complex.im_ofReal_mul, h1, h2, Complex.ofReal_im, Complex.ofReal_im]
  ring

/-- The sum of `F_{s,Λ}` over the points of `m⁻¹ Λ`, different from `0` modulo `Λ`. The finite set
`R` has exactly one representative of each class of `m⁻¹ Λ / Λ` different from `Λ`. -/
theorem sum_periodicRiesz_division_points {m : ℕ} (hm : 0 < m) {R : Finset (Euc d)}
    (hR : ∀ x ∈ R, (m : ℝ) • x ∈ Λ ∧ x ∉ Λ)
    (hR' : ∀ y, (m : ℝ) • y ∈ Λ → y ∉ Λ → ∃! x, x ∈ R ∧ y - x ∈ Λ) {s : ℂ} (hs : s ≠ d) :
    ∑ x ∈ R, periodicRiesz Λ s x = ((m : ℂ) ^ s - 1) * epsteinZeta Λ s +
      R.card * (2 * (π : ℂ) ^ ((d : ℂ) / 2) * ((ZLattice.covolume Λ : ℝ) : ℂ)⁻¹ /
        (Complex.Gamma (s / 2) * (d - s))) := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hconn : IsPreconnected ({(d : ℂ)}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) _).isPreconnected
  have hL : DifferentiableOn ℂ (fun s ↦ ∑ x ∈ R, periodicRiesz Λ s x) {(d : ℂ)}ᶜ :=
    (Differentiable.fun_sum fun x hx ↦
      differentiable_periodicRiesz Λ (hR x hx).2).differentiableOn
  have hrhs : DifferentiableOn ℂ (fun s ↦ ((m : ℂ) ^ s - 1) * epsteinZeta Λ s +
      R.card * (2 * (π : ℂ) ^ ((d : ℂ) / 2) * ((ZLattice.covolume Λ : ℝ) : ℂ)⁻¹ /
        (Complex.Gamma (s / 2) * (d - s)))) {(d : ℂ)}ᶜ := by
    have hpow : Differentiable ℂ fun s : ℂ ↦ (m : ℂ) ^ s - 1 :=
      (differentiable_id.const_cpow (.inl hm0)).sub_const 1
    have hgamma : Differentiable ℂ fun s : ℂ ↦ (Complex.Gamma (s / 2))⁻¹ :=
      Complex.differentiable_one_div_Gamma.comp (differentiable_id.div_const 2)
    have hpole : DifferentiableOn ℂ (fun s : ℂ ↦ ((d : ℂ) - s)⁻¹) {(d : ℂ)}ᶜ :=
      (differentiableOn_id.const_sub _).inv fun z hz ↦ sub_ne_zero.mpr (Ne.symm hz)
    refine (hpow.differentiableOn.mul (differentiableOn_epsteinZeta Λ)).add
      (DifferentiableOn.const_mul ?_ _)
    simp only [div_eq_mul_inv _ (Complex.Gamma _ * _), mul_inv]
    exact (hgamma.differentiableOn.mul hpole).const_mul _
  have hz₀ : (d : ℂ) + 1 ∈ ({(d : ℂ)}ᶜ : Set ℂ) := by simp
  have hhalf : ∀ᶠ z : ℂ in 𝓝 ((d : ℂ) + 1), (d : ℝ) < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  refine (hL.analyticOnNhd isOpen_compl_singleton).eqOn_of_preconnected_of_eventuallyEq
    (hrhs.analyticOnNhd isOpen_compl_singleton) hconn hz₀ ?_ hs
  filter_upwards [hhalf] with z hz
  rw [Finset.sum_congr rfl fun x hx ↦ periodicRiesz_eq_epsteinHurwitz_add Λ hz (hR x hx).2,
    Finset.sum_add_distrib, sum_epsteinHurwitz_division_points Λ hm hR hR' hz,
    epsteinZeta_eq_tsum Λ hz, Finset.sum_const, nsmul_eq_mul]

/-- **Terras.** If `0 < δ < 1` and `d` is large, then `ζ_Λ(δ d) > 0` for every lattice of `ℝ^d` with
`|Λ| = 1` and a vector `v ≠ 0` with `|v|² ≤ δ d / (2πe)`. The condition printed in Remark 2 is
`|v|² ≤ δ² d / (πe)`, see `NOTEBOOK.md`. -/
theorem epsteinZeta_pos_of_short_vector {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ d : ℕ in atTop, ∀ (Λ : Submodule ℤ (Euc d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ],
      ZLattice.covolume Λ = 1 →
      (∃ v ∈ Λ, v ≠ 0 ∧ ‖v‖ ^ 2 ≤ δ * d / (2 * π * Real.exp 1)) →
      0 < (epsteinZeta Λ ((δ * d : ℝ) : ℂ)).re :=
  eventually_re_epsteinZeta_pos hδ hδ1

end PeriodicRiesz
