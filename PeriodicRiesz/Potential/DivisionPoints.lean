/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Potential.Basic

/-!
# The sum of the Epstein–Hurwitz zeta function over the division points

For `Re s > d` and a set `R` of representatives of the nonzero classes of `m⁻¹ Λ / Λ`,
`∑_{x ∈ R} ζ_Λ(s; x) = (m^s - 1) ζ_Λ(s)`. This is the computation in the half-plane of convergence
behind `PeriodicRiesz.sum_periodicRiesz_division_points`.
-/

public section

open Module

namespace PeriodicRiesz

variable {d : ℕ} (Λ : Submodule ℤ (Euc d))

/-- The nonzero points of `Λ` are the `m (x + v)`, `x ∈ R`, `v ∈ Λ`, together with the `m v`,
`v ∈ Λ \ {0}`, each of them once. -/
private lemma exists_equiv_division_points {m : ℕ} (hm : 0 < m) {R : Finset (Euc d)}
    (hR : ∀ x ∈ R, (m : ℝ) • x ∈ Λ ∧ x ∉ Λ)
    (hR' : ∀ y, (m : ℝ) • y ∈ Λ → y ∉ Λ → ∃! x, x ∈ R ∧ y - x ∈ Λ) :
    ∃ e : (R × Λ) ⊕ {v : Λ // v ≠ 0} ≃ {w : Λ // w ≠ 0},
      (∀ p : R × Λ, ((e (.inl p)).val : Euc d) = (m : ℝ) • ((p.1 : Euc d) + p.2)) ∧
      ∀ v : {v : Λ // v ≠ 0}, ((e (.inr v)).val : Euc d) = (m : ℝ) • (v.val : Euc d) := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hmemv (v : Λ) : (m : ℝ) • (v : Euc d) ∈ Λ := by
    rw [Nat.cast_smul_eq_nsmul]
    exact nsmul_mem v.property m
  have hmem (x : R) (v : Λ) : (m : ℝ) • ((x : Euc d) + v) ∈ Λ := by
    rw [smul_add]
    exact add_mem (hR _ x.property).1 (hmemv v)
  have hnot (x : R) (v : Λ) : (x : Euc d) + v ∉ Λ := fun h ↦
    (hR _ x.property).2 (by simpa using sub_mem h v.property)
  have hne (x : R) (v : Λ) : (⟨_, hmem x v⟩ : Λ) ≠ 0 := by
    intro h
    have h0 : (m : ℝ) • ((x : Euc d) + v) = 0 := by simpa using congrArg Subtype.val h
    refine hnot x v ?_
    rw [(smul_eq_zero.mp h0).resolve_left hm0]
    exact zero_mem Λ
  have hne' (v : {v : Λ // v ≠ 0}) : (⟨_, hmemv v.val⟩ : Λ) ≠ 0 := by
    intro h
    have h0 : (m : ℝ) • ((v.val : Λ) : Euc d) = 0 := by simpa using congrArg Subtype.val h
    exact v.property (by simpa using (smul_eq_zero.mp h0).resolve_left hm0)
  let g : (R × Λ) ⊕ {v : Λ // v ≠ 0} → {w : Λ // w ≠ 0} :=
    Sum.elim (fun p ↦ ⟨⟨_, hmem p.1 p.2⟩, hne p.1 p.2⟩) (fun v ↦ ⟨⟨_, hmemv v.val⟩, hne' v⟩)
  have hinj : Function.Injective g := by
    have hcancel {y z : Euc d} (h : (m : ℝ) • y = (m : ℝ) • z) : y = z :=
      smul_right_injective (Euc d) hm0 h
    rintro (⟨x, v⟩ | v) (⟨x', v'⟩ | v') h <;>
      simp only [g, Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at h
    · have h1 : (x : Euc d) + v = x' + v' := hcancel h
      have h2 : (x : Euc d) - x' ∈ Λ := by
        rw [show (x : Euc d) - x' = v' - v by
          rw [sub_eq_sub_iff_add_eq_add, h1, add_comm]]
        exact sub_mem v'.property v.property
      have hx : x = x' := by
        have hu := hR' x (hR _ x.property).1 (hR _ x.property).2
        refine Subtype.ext (hu.unique ⟨x.property, ?_⟩ ⟨x'.property, h2⟩)
        simp
      subst hx
      have hv : v = v' := Subtype.ext (add_left_cancel h1)
      rw [hv]
    · have h1 : (x : Euc d) + v = (v'.val : Euc d) := hcancel h
      exact absurd (h1 ▸ v'.val.property) (hnot x v)
    · have h1 : (v.val : Euc d) = (x' : Euc d) + v' := hcancel h
      exact absurd (h1 ▸ v.val.property) (hnot x' v')
    · have h1 : (v.val : Euc d) = v'.val := hcancel h
      exact congrArg Sum.inr (Subtype.ext (Subtype.ext h1))
  have hsurj : Function.Surjective g := by
    rintro ⟨w, hw⟩
    set y : Euc d := (m : ℝ)⁻¹ • (w : Euc d)
    have hmy : (m : ℝ) • y = w := smul_inv_smul₀ hm0 _
    by_cases hyΛ : y ∈ Λ
    · have hy0 : (⟨y, hyΛ⟩ : Λ) ≠ 0 := by
        intro h
        have h0 : y = 0 := by simpa using congrArg Subtype.val h
        rw [h0, smul_zero] at hmy
        exact hw (Subtype.ext hmy.symm)
      exact ⟨.inr ⟨⟨y, hyΛ⟩, hy0⟩, Subtype.ext (Subtype.ext hmy)⟩
    · obtain ⟨x, ⟨hxR, hxy⟩, -⟩ := hR' y (hmy ▸ w.property) hyΛ
      refine ⟨.inl (⟨x, hxR⟩, ⟨y - x, hxy⟩), Subtype.ext (Subtype.ext ?_)⟩
      change (m : ℝ) • (x + (y - x)) = w
      rw [add_sub_cancel]
      exact hmy
  exact ⟨.ofBijective g ⟨hinj, hsurj⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- `∑_{x ∈ R} ζ_Λ(s; x) = (m^s - 1) ∑_{v ∈ Λ \ {0}} |v|^{-s}` for `Re s > d`: the map
`(x, v) ↦ m (x + v)`, together with `v ↦ m v`, is a bijection onto `Λ \ {0}`. -/
theorem sum_epsteinHurwitz_division_points {m : ℕ} (hm : 0 < m) {R : Finset (Euc d)}
    (hR : ∀ x ∈ R, (m : ℝ) • x ∈ Λ ∧ x ∉ Λ)
    (hR' : ∀ y, (m : ℝ) • y ∈ Λ → y ∉ Λ → ∃! x, x ∈ R ∧ y - x ∈ Λ) {s : ℂ}
    (hs : (d : ℝ) < s.re) :
    ∑ x ∈ R, epsteinHurwitz Λ s x =
      ((m : ℂ) ^ s - 1) * ∑' v : {v : Λ // v ≠ 0}, ((‖(v : Euc d)‖ : ℝ) : ℂ) ^ (-s) := by
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  set f : Euc d → ℂ := fun y ↦ ((‖y‖ : ℝ) : ℂ) ^ (-s) with hf
  have hsum (x : Euc d) : Summable fun v : Λ ↦ f (x + v) :=
    .of_norm (summable_norm_epsteinHurwitz Λ hs x)
  have hscale (y : Euc d) : f ((m : ℝ) • y) = (m : ℂ) ^ (-s) * f y := by
    simp only [hf, norm_smul, Real.norm_natCast, Complex.ofReal_mul]
    rw [Complex.ofReal_mul_cpow (Nat.cast_nonneg m), Complex.ofReal_natCast]
  obtain ⟨e, hel, her⟩ := exists_equiv_division_points Λ hm hR hR'
  have hzsum : Summable fun v : {v : Λ // v ≠ 0} ↦ f (v.val : Euc d) :=
    ((hsum 0).congr fun v ↦ by rw [zero_add]).subtype _
  have hpsum : Summable fun p : R × Λ ↦ f ((p.1 : Euc d) + p.2) := by
    refine .of_norm ((summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨fun x ↦ ?_, ?_⟩)
    · exact (hsum x).norm
    · exact Summable.of_finite
  have hp : ∑' p : R × Λ, f ((p.1 : Euc d) + p.2) = ∑ x ∈ R, epsteinHurwitz Λ s x := by
    rw [hpsum.tsum_prod' fun x ↦ hsum x, tsum_fintype]
    exact Finset.sum_coe_sort R fun x ↦ ∑' v : Λ, f (x + v)
  have hl (p : R × Λ) :
      f ((e (.inl p)).val : Euc d) = (m : ℂ) ^ (-s) * f ((p.1 : Euc d) + p.2) := by
    rw [hel, hscale]
  have hr (v : {v : Λ // v ≠ 0}) :
      f ((e (.inr v)).val : Euc d) = (m : ℂ) ^ (-s) * f (v.val : Euc d) := by
    rw [her, hscale]
  have key : ∑' v : {v : Λ // v ≠ 0}, f (v.val : Euc d) = (m : ℂ) ^ (-s) *
      (∑ x ∈ R, epsteinHurwitz Λ s x + ∑' v : {v : Λ // v ≠ 0}, f (v.val : Euc d)) := by
    have he := e.tsum_eq fun w ↦ f (w.val : Euc d)
    conv_lhs => rw [← he]
    rw [Summable.tsum_sum ((hpsum.mul_left _).congr fun p ↦ (hl p).symm)
        ((hzsum.mul_left _).congr fun v ↦ (hr v).symm),
      tsum_congr hl, tsum_congr hr, tsum_mul_left, tsum_mul_left, hp, mul_add]
  have hinv : (m : ℂ) ^ s * (m : ℂ) ^ (-s) = 1 := by
    rw [Complex.cpow_neg, mul_inv_cancel₀]
    simp [Complex.cpow_eq_zero_iff, hmC]
  change ∑ x ∈ R, epsteinHurwitz Λ s x =
    ((m : ℂ) ^ s - 1) * ∑' v : {v : Λ // v ≠ 0}, f (v.val : Euc d)
  linear_combination (-(m : ℂ) ^ s) * key -
    (∑ x ∈ R, epsteinHurwitz Λ s x + ∑' v : {v : Λ // v ≠ 0}, f (v.val : Euc d)) * hinv

end PeriodicRiesz
