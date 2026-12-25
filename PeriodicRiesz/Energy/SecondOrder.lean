/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Energy.StabilityLimit

/-!
# The second order term of the minimal energy

The asymptotic formula (2) of J. Marzo, J. Ortega-Cerdà, *Expected Riesz energy of some
determinantal processes on flat tori*, Constr. Approx. 47 (2018), 75–88: for `0 < s < d` there is a
constant `C_{s,d}`, the same for all lattices, with
`ℰ_{s,Λ}(n) = 2π^{d/2} |Λ|⁻¹ / (Γ(s/2) (d - s)) n² + C_{s,d} |Λ|^{-s/d} n^{1+s/d} + o(n^{1+s/d})`.
This is a theorem of D. Hardin, E. Saff, B. Simanek and Y. Su, *Next order energy asymptotics for
Riesz potentials on flat tori*, Int. Math. Res. Not. 2017. The proof here is a different one, see
`blueprint/M09_SecondOrder.md`.
-/

public section

open MeasureTheory Metric Set Filter Module Topology Asymptotics
open scoped ENNReal Real

namespace PeriodicRiesz

variable {d : ℕ} {s : ℝ}

/-! ### Commensurable lattices -/

/-- The constant of the asymptotic formula (2) for a lattice is unique. -/
theorem HasSecondOrderTerm.unique {Λ : Submodule ℤ (Euc d)} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hs : 0 < s) (hsd : s < d) {C C' : ℝ} (hC : HasSecondOrderTerm Λ s C)
    (hC' : HasSecondOrderTerm Λ s C') : C = C' := by
  have hV := ZLattice.covolume_pos Λ
  have h := tendsto_nhds_unique ((hasSecondOrderTerm_iff hs hsd _ _).1 hC)
    ((hasSecondOrderTerm_iff hs hsd _ _).1 hC')
  exact mul_right_cancel₀ (Real.rpow_pos_of_pos hV _).ne' h

/-- A sublattice of `Λ` has finite index in `Λ`: representatives of the classes, and a multiple of
`Λ` contained in the sublattice. -/
private lemma exists_representatives {Λ Λ' : Submodule ℤ (Euc d)} [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] [DiscreteTopology Λ'] [IsZLattice ℝ Λ'] (hle : Λ' ≤ Λ) :
    ∃ (N : ℕ) (ρ : Fin N → Euc d), 0 < N ∧ (∀ i, ρ i ∈ Λ) ∧ (∀ i j, i ≠ j → ρ i - ρ j ∉ Λ') ∧
      (∀ y ∈ Λ, ∃ i, y - ρ i ∈ Λ') ∧ ∀ y ∈ Λ, (N : ℝ) • y ∈ Λ' := by
  set H := Λ'.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup with hH
  have h0 : H.index ≠ 0 := by
    have h1 := ZLattice.covolume_div_covolume_eq_relIndex' Λ' Λ hle
    have h2 := div_pos (ZLattice.covolume_pos Λ') (ZLattice.covolume_pos Λ)
    intro h
    rw [AddSubgroup.relIndex, ← hH, h, Nat.cast_zero] at h1
    exact h2.ne' h1
  have hfin : Finite (Λ.toAddSubgroup ⧸ H) := Nat.finite_of_card_ne_zero h0
  let e : Fin H.index ≃ (Λ.toAddSubgroup ⧸ H) := (Finite.equivFin _).symm
  have hmk : ∀ i, (QuotientAddGroup.mk (e i).out : Λ.toAddSubgroup ⧸ H) = e i := fun i ↦
    QuotientAddGroup.out_eq' _
  refine ⟨H.index, fun i ↦ ((e i).out : Euc d), Nat.pos_of_ne_zero h0, fun i ↦ (e i).out.property,
    fun i j hij h ↦ hij ?_, fun y hy ↦ ⟨e.symm (QuotientAddGroup.mk ⟨y, hy⟩), ?_⟩, fun y hy ↦ ?_⟩
  · refine (e.injective ?_).symm
    rw [← hmk i, ← hmk j, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    simpa [sub_eq_neg_add] using h
  · have h1 := hmk (e.symm (QuotientAddGroup.mk ⟨y, hy⟩))
    rw [e.apply_symm_apply, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at h1
    simpa [sub_eq_neg_add] using h1
  · have h1 := H.nsmul_index_mem ⟨y, hy⟩
    rw [AddSubgroup.mem_addSubgroupOf] at h1
    rw [Nat.cast_smul_eq_nsmul]
    simpa using h1

/-- A lattice and a sublattice have the same constant. -/
theorem HasSecondOrderTerm.eq_of_sublattice {b b' : Basis (Fin d) ℝ (Euc d)} (hs : 0 < s)
    (hsd : s < d) {C C' : ℝ} (hC : HasSecondOrderTerm (latticeOf b) s C)
    (hC' : HasSecondOrderTerm (latticeOf b') s C') (hle : latticeOf b' ≤ latticeOf b) :
    C' = C := by
  obtain ⟨N, ρ, hN, hρ, hinj, hsurj, hmul⟩ := exists_representatives hle
  refine (hC.le_of_sublattice hs hsd hC' hle hρ hinj hsurj).antisymm ?_
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set b₂ := b.map (LinearEquiv.smulOfNeZero ℝ (Euc d) (N : ℝ) hN0.ne')
  have h2 : ∀ x, (N : ℝ) • x ∈ latticeOf b₂ ↔ x ∈ latticeOf b :=
    map_mem_latticeOf_map b (LinearEquiv.smulOfNeZero ℝ (Euc d) (N : ℝ) hN0.ne')
  have hle₂ : latticeOf b₂ ≤ latticeOf b' := fun y hy ↦ by
    rw [← smul_inv_smul₀ hN0.ne' y] at hy ⊢
    exact hmul _ ((h2 _).1 hy)
  obtain ⟨N₂, ρ₂, -, hρ₂, hinj₂, hsurj₂, -⟩ := exists_representatives hle₂
  exact hC'.le_of_sublattice hs hsd (hC.smul hs hsd hN0 h2) hle₂ hρ₂ hinj₂ hsurj₂

/-! ### Rational lattices near a lattice -/

/-- The basis of `ℤ^d`. -/
private noncomputable abbrev stdBasis (d : ℕ) : Basis (Fin d) ℝ (Euc d) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis

private lemma mem_std_iff {x : Euc d} : x ∈ latticeOf (stdBasis d) ↔ ∀ i, ∃ z : ℤ, x i = z := by
  rw [(stdBasis d).mem_span_iff_repr_mem ℤ]
  simp [eq_comm]

private lemma tendsto_floor_div (y : ℝ) :
    Tendsto (fun m : ℕ ↦ (⌊(m : ℝ) * y⌋ : ℝ) / m) atTop (𝓝 y) := by
  have h0 : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ h0)
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 := Int.floor_le ((m : ℝ) * y)
  have h2 := Int.lt_floor_add_one ((m : ℝ) * y)
  have h3 : (⌊(m : ℝ) * y⌋ : ℝ) / m - y = (⌊(m : ℝ) * y⌋ - m * y) * (m : ℝ)⁻¹ := by field_simp
  rw [h3, norm_mul, Real.norm_of_nonneg (inv_pos.2 hm0).le]
  refine mul_le_of_le_one_left (inv_pos.2 hm0).le (abs_le.2 ⟨?_, ?_⟩) <;> linarith

/-- For each lattice there is a linear map near the identity onto a lattice with a multiple
contained in `ℤ^d`. -/
private lemma exists_rational_near (b : Basis (Fin d) ℝ (Euc d)) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) : ∃ (L : Euc d ≃ₗ[ℝ] Euc d) (m : ℕ), 0 < m ∧
      (∀ x ∈ latticeOf (b.map L), (m : ℝ) • x ∈ latticeOf (stdBasis d)) ∧
      (∀ x, ‖L x - x‖ ≤ δ * ‖x‖) ∧
      |ZLattice.covolume (latticeOf (b.map L)) - ZLattice.covolume (latticeOf b)| < δ := by
  set w : ℕ → Fin d → Euc d := fun m j ↦ WithLp.toLp 2 fun i ↦ (⌊(m : ℝ) * b j i⌋ : ℝ) / m
  have hwt : ∀ j, Tendsto (fun m ↦ w m j) atTop (𝓝 (b j)) := fun j ↦
    ((PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).tendsto _).comp
      (tendsto_pi_nhds.2 fun i ↦ tendsto_floor_div (b j i))
  have h1 : Tendsto (fun m ↦ ∑ j, ‖LinearMap.toContinuousLinearMap (b.coord j)‖ *
      ‖w m j - b j‖) atTop (𝓝 0) := by
    have h : ∀ j ∈ Finset.univ, Tendsto (fun m ↦ ‖LinearMap.toContinuousLinearMap (b.coord j)‖ *
        ‖w m j - b j‖) atTop (𝓝 0) := fun j _ ↦ by
      simpa using ((hwt j).sub_const (b j)).norm.const_mul
        ‖LinearMap.toContinuousLinearMap (b.coord j)‖
    simpa using tendsto_finsetSum _ h
  have h2 : Tendsto (fun m ↦ |(Matrix.of fun i j ↦ w m j i).det|) atTop
      (𝓝 |(Matrix.of fun i j ↦ b j i).det|) := by
    have h : Tendsto (fun m ↦ Matrix.of fun i j ↦ w m j i) atTop
        (𝓝 (Matrix.of fun i j ↦ b j i)) :=
      tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ tendsto_floor_div (b j i)
    exact (((continuous_id.matrix_det).tendsto _).comp h).abs
  obtain ⟨m, hm1, hm2, hm0⟩ := ((h1.eventually_lt_const hδ).and
    (((tendsto_iff_norm_sub_tendsto_zero.1 h2).eventually_lt_const hδ).and
      (eventually_gt_atTop 0))).exists
  set L₀ : Euc d →ₗ[ℝ] Euc d := b.constr ℝ (w m)
  have hnear : ∀ x, ‖L₀ x - x‖ ≤ δ * ‖x‖ := by
    intro x
    have h3 : L₀ x - x = ∑ j, b.repr x j • (w m j - b j) := by
      simp only [smul_sub, Finset.sum_sub_distrib, b.sum_repr]
      exact congrArg (· - x) (b.constr_apply_fintype ℝ (w m) x)
    calc ‖L₀ x - x‖ ≤ ∑ j, ‖b.repr x j • (w m j - b j)‖ := by
          rw [h3]
          exact norm_sum_le _ _
      _ ≤ ∑ j, ‖LinearMap.toContinuousLinearMap (b.coord j)‖ * ‖w m j - b j‖ * ‖x‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have h4 := (LinearMap.toContinuousLinearMap (b.coord j)).le_opNorm x
          rw [norm_smul, mul_right_comm]
          exact mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
      _ ≤ δ * ‖x‖ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right hm1.le (norm_nonneg _)
  have hinj : Function.Injective L₀ := by
    refine (injective_iff_map_eq_zero L₀).2 fun x hx ↦ ?_
    have h3 := hnear x
    rw [hx, zero_sub, norm_neg] at h3
    by_contra hne
    have := norm_pos_iff.2 hne
    nlinarith
  set L := LinearEquiv.ofInjectiveEndo L₀ hinj
  have hLw : ∀ j, (b.map L) j = w m j := fun j ↦ b.constr_basis ℝ (w m) j
  refine ⟨L, m, hm0, fun x hx ↦ ?_, hnear, ?_⟩
  · have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      refine mem_std_iff.2 fun i ↦ ⟨⌊(m : ℝ) * b j i⌋, ?_⟩
      rw [hLw, PiLp.smul_apply, smul_eq_mul]
      exact mul_div_cancel₀ _ hm'
    | zero => simp
    | add x y _ _ hx hy =>
      rw [smul_add]
      exact add_mem hx hy
    | smul a x _ hx =>
      rw [smul_comm]
      exact Submodule.smul_mem _ a hx
  · rw [covolume_latticeOf, covolume_latticeOf]
    simp only [hLw]
    exact hm2

/-- The lattices near `Λ` with the constant of `ℤ^d`. -/
private lemma exists_near_std (b : Basis (Fin d) ℝ (Euc d)) (hs : 0 < s) (hsd : s < d) {C : ℝ}
    (hC : HasSecondOrderTerm (latticeOf (stdBasis d)) s C) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ L : Euc d ≃ₗ[ℝ] Euc d, HasSecondOrderTerm (latticeOf (b.map L)) s C ∧
      (∀ x, ‖L x - x‖ ≤ δ * ‖x‖) ∧
      |ZLattice.covolume (latticeOf (b.map L)) - ZLattice.covolume (latticeOf b)| < δ := by
  obtain ⟨L, m, hm, hmem, hL, hV⟩ := exists_rational_near b hδ hδ1
  refine ⟨L, ?_, hL, hV⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨C₁, hC₁⟩ := exists_hasSecondOrderTerm hs hsd (b.map L)
  set b₂ := (b.map L).map (LinearEquiv.smulOfNeZero ℝ (Euc d) (m : ℝ) hm0.ne')
  have h2 : ∀ x, (m : ℝ) • x ∈ latticeOf b₂ ↔ x ∈ latticeOf (b.map L) :=
    map_mem_latticeOf_map _ (LinearEquiv.smulOfNeZero ℝ (Euc d) (m : ℝ) hm0.ne')
  have hle : latticeOf b₂ ≤ latticeOf (stdBasis d) := fun y hy ↦ by
    rw [← smul_inv_smul₀ hm0.ne' y] at hy ⊢
    exact hmem _ ((h2 _).1 hy)
  rwa [hC.eq_of_sublattice hs hsd (hC₁.smul hs hsd hm0 h2) hle] at hC₁

/-- The numbers `δ` for the bound `ε`. -/
private lemma exists_delta (V : ℝ) {ε : ℝ} (hε : 0 < ε) (d : ℕ) : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
    δ < ε ∧ (1 + δ) / (1 - δ) < 1 + ε ∧ |(1 - δ) ^ d * V - V| < ε ∧
      ∀ V', |V' - V| < δ → |((1 + δ)⁻¹) ^ d * V' - V| < ε := by
  have h1 : ContinuousAt (fun δ : ℝ ↦ (1 + δ) / (1 - δ)) 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have h2 : ContinuousAt (fun δ : ℝ ↦ |(1 - δ) ^ d * V - V|) 0 := by fun_prop
  have h3 : ContinuousAt (fun δ : ℝ ↦ δ + |((1 + δ)⁻¹) ^ d * V - V|) 0 := by
    have : ContinuousAt (fun δ : ℝ ↦ (1 + δ)⁻¹) 0 := ContinuousAt.inv₀ (by fun_prop) (by norm_num)
    fun_prop
  have e1 := h1.eventually_lt_const (show (1 + (0 : ℝ)) / (1 - 0) < 1 + ε by simpa using hε)
  have e2 := h2.eventually_lt_const (show |(1 - (0 : ℝ)) ^ d * V - V| < ε by simpa using hε)
  have e3 := h3.eventually_lt_const
    (show (0 : ℝ) + |((1 + (0 : ℝ))⁻¹) ^ d * V - V| < ε by simpa using hε)
  have e4 : ∀ᶠ δ : ℝ in 𝓝 0, δ < min 1 ε := gt_mem_nhds (by positivity)
  obtain ⟨δ, ⟨⟨⟨h4, h5⟩, h6⟩, h7⟩, h8⟩ := ((((e1.and e2).and e3).and e4).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and self_mem_nhdsWithin |>.exists
  have hδ : 0 < δ := h8
  refine ⟨δ, hδ, h7.trans_le (min_le_left _ _), h7.trans_le (min_le_right _ _), h4, h5,
    fun V' hV' ↦ ?_⟩
  have h9 : ((1 + δ)⁻¹) ^ d ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have h10 : 0 ≤ ((1 + δ)⁻¹) ^ d := by positivity
  calc |((1 + δ)⁻¹) ^ d * V' - V|
      = |((1 + δ)⁻¹) ^ d * (V' - V) + (((1 + δ)⁻¹) ^ d * V - V)| := by ring_nf
    _ ≤ |((1 + δ)⁻¹) ^ d * (V' - V)| + |((1 + δ)⁻¹) ^ d * V - V| := abs_add_le _ _
    _ ≤ |V' - V| + |((1 + δ)⁻¹) ^ d * V - V| := by
        rw [abs_mul, abs_of_nonneg h10]
        exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) h9) le_rfl
    _ < ε := by linarith

/-- Every lattice has the constant of `ℤ^d`. -/
private lemma hasSecondOrderTerm_of_std (b : Basis (Fin d) ℝ (Euc d)) (hs : 0 < s) (hsd : s < d)
    {C : ℝ} (hC : HasSecondOrderTerm (latticeOf (stdBasis d)) s C) :
    HasSecondOrderTerm (latticeOf b) s C := by
  obtain ⟨C₁, hC₁⟩ := exists_hasSecondOrderTerm hs hsd b
  have hV := ZLattice.covolume_pos (latticeOf b)
  set V := ZLattice.covolume (latticeOf b)
  have hnorm {δ : ℝ} {L : Euc d ≃ₗ[ℝ] Euc d} (hL : ∀ x, ‖L x - x‖ ≤ δ * ‖x‖) (x : Euc d) :
      ‖L x‖ ≤ (1 + δ) * ‖x‖ ∧ (1 - δ) * ‖x‖ ≤ ‖L x‖ := by
    have h1 := hL x
    have h2 := norm_add_le (L x - x) x
    have h3 := norm_sub_norm_le x (L x)
    rw [sub_add_cancel] at h2
    rw [norm_sub_rev] at h3
    constructor <;> linarith
  -- from `Λ` onto a rational lattice
  have h1 : C ≤ C₁ := by
    refine HasSecondOrderTerm.le_of_near hs hsd hV fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hδ1, -, hl, -, hV'⟩ := exists_delta V hε d
    obtain ⟨L, hCL, hL, hVL⟩ := exists_near_std b hs hsd hC hδ hδ1
    have hc : 0 < (1 + δ)⁻¹ := by positivity
    set S := LinearEquiv.smulOfNeZero ℝ (Euc d) (1 + δ)⁻¹ hc.ne'
    have hS : ∀ x, (1 + δ)⁻¹ • x ∈ latticeOf ((b.map L).map S) ↔ x ∈ latticeOf (b.map L) :=
      map_mem_latticeOf_map _ S
    have hAx : ∀ x, ‖(L.trans S) x‖ = (1 + δ)⁻¹ * ‖L x‖ := fun x ↦ by
      change ‖(1 + δ)⁻¹ • L x‖ = _
      rw [norm_smul, Real.norm_of_nonneg hc.le]
    refine ⟨b, (b.map L).map S, L.trans S, (1 + δ) / (1 - δ), hC₁, hCL.smul hs hsd hc hS,
      fun x ↦ (hS _).trans (map_mem_latticeOf_map b L x), fun x ↦ ?_, fun x ↦ ?_,
      (one_le_div (by linarith)).2 (by linarith), hl, by simpa [V] using hε, ?_⟩
    · rw [hAx, inv_mul_le_iff₀ (by positivity)]
      exact (hnorm hL x).1
    · rw [hAx, div_div_eq_mul_div, div_eq_inv_mul, mul_comm ‖x‖]
      exact mul_le_mul_of_nonneg_left (hnorm hL x).2 hc.le
    · rw [covolume_smul hc hS]
      exact hV' _ hVL
  -- from a rational lattice onto `Λ`
  have h2 : C₁ ≤ C := by
    refine HasSecondOrderTerm.le_of_near hs hsd hV fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hδ1, hδε, hl, hV', -⟩ := exists_delta V hε d
    obtain ⟨L, hCL, hL, hVL⟩ := exists_near_std b hs hsd hC hδ hδ1
    have hc : 0 < 1 - δ := by linarith
    set S := LinearEquiv.smulOfNeZero ℝ (Euc d) (1 - δ) hc.ne'
    have hS : ∀ x, (1 - δ) • x ∈ latticeOf (b.map S) ↔ x ∈ latticeOf b := map_mem_latticeOf_map _ S
    have hAx : ∀ x, ‖(L.symm.trans S) x‖ = (1 - δ) * ‖L.symm x‖ := fun x ↦ by
      change ‖(1 - δ) • L.symm x‖ = _
      rw [norm_smul, Real.norm_of_nonneg hc.le]
    have hn := fun x ↦ hnorm hL (L.symm x)
    simp only [L.apply_symm_apply] at hn
    refine ⟨b.map L, b.map S, L.symm.trans S, (1 + δ) / (1 - δ), hCL, hC₁.smul hs hsd hc hS,
      fun x ↦ (hS _).trans ?_, fun x ↦ ?_, fun x ↦ ?_,
      (one_le_div (by linarith)).2 (by linarith), hl, hVL.trans hδε, ?_⟩
    · have h3 := map_mem_latticeOf_map b L (L.symm x)
      rw [L.apply_symm_apply] at h3
      exact h3.symm
    · rw [hAx]
      exact (hn x).2
    · rw [hAx, div_div_eq_mul_div, mul_comm ‖x‖, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hc.le
      rw [div_le_iff₀' (by positivity)]
      exact (hn x).1
    · rw [covolume_smul hc hS]
      exact hV'
  rwa [h2.antisymm h1] at hC₁

/-! ### The theorem -/

/-- **Formula (2)**, the theorem of Hardin, Saff, Simanek and Su: the asymptotic formula for the
minimal energy holds for every lattice with the same constant `C_{s,d}`. -/
theorem hasSecondOrderTerm (b : Basis (Fin d) ℝ (Euc d)) (hs : 0 < s) (hsd : s < d) :
    HasSecondOrderTerm (latticeOf b) s (secondOrderConst d s) := by
  have : (0 : ℝ) < d := hs.trans hsd
  obtain ⟨C, hC⟩ := exists_hasSecondOrderTerm hs hsd (stdBasis d)
  have hV : ZLattice.covolume (latticeOf (stdBasis d)) = 1 := by
    have h : (Matrix.of fun i j ↦ stdBasis d j i) = 1 := by
      ext i j
      simp [Matrix.one_apply]
    rw [covolume_latticeOf, h, Matrix.det_one, abs_one]
  have h1 : secondOrderConst d s = C := by
    refine Tendsto.limUnder_eq ?_
    have h2 := hC.tendsto_div_nhds_zero.add_const C
    rw [zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h3 : (n : ℝ) ^ (1 + s / d) ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
    rw [hV, Real.one_rpow, mul_one, ← sub_sub, sub_div, mul_div_cancel_right₀ _ h3, sub_add_cancel]
  rw [h1]
  exact hasSecondOrderTerm_of_std b hs hsd hC

/-- If the asymptotic formula (2) holds for a lattice with the constant `C`, then
`C = C_{s,d}`. -/
theorem HasSecondOrderTerm.eq_secondOrderConst (b : Basis (Fin d) ℝ (Euc d)) (hs : 0 < s)
    (hsd : s < d) {C : ℝ} (hC : HasSecondOrderTerm (latticeOf b) s C) :
    C = secondOrderConst d s :=
  hC.unique hs hsd (hasSecondOrderTerm b hs hsd)

/-! ### The bounds for the constant -/

/-- The bound of Section 2.1 for the ball: `C_{s,d} ≤ A_{s,d}`. -/
theorem secondOrderTerm_le_constA (hs : 0 < s) (hsd : s < d) :
    secondOrderConst d s ≤ constA d s :=
  (hasSecondOrderTerm (EuclideanSpace.basisFun (Fin d) ℝ).toBasis hs hsd).le_constA _ hs hsd

/-- The bound of Section 2.1 for a bounded set `D` with `|Λ| |D| = 1`. -/
theorem secondOrderTerm_le_contEnergy (b : Basis (Fin d) ℝ (Euc d)) (hs : 0 < s) (hsd : s < d)
    {D : Set (Euc d)} (hD : MeasurableSet D) (hDb : Bornology.IsBounded D)
    (hv : ZLattice.covolume (latticeOf b) * volume.real D = 1) :
    secondOrderConst d s ≤ -(π ^ (s - (d : ℝ) / 2) * Real.Gamma ((d - s) / 2) /
        (Real.Gamma (s / 2) * ZLattice.covolume (latticeOf b) ^ (1 - s / d)) *
        contEnergy (dualMeasure (latticeOf b)) D (d - s)) :=
  (hasSecondOrderTerm b hs hsd).le_contEnergy b hs hsd hD hDb hv

/-- The bound of Hardin, Saff, Simanek and Su in Section 1.3: `C_{s,d} ≤ ζ_Λ(s)` if `|Λ| = 1`. -/
theorem secondOrderTerm_le_epsteinZeta (b : Basis (Fin d) ℝ (Euc d)) (hs : 0 < s) (hsd : s < d)
    (hΛ : ZLattice.covolume (latticeOf b) = 1) :
    secondOrderConst d s ≤ (epsteinZeta (latticeOf b) s).re :=
  (hasSecondOrderTerm b hs hsd).le_epsteinZeta b hs hsd hΛ

/-- Section 1.3: `C_{s,d} < 0`. -/
theorem secondOrderTerm_neg (hs : 0 < s) (hsd : s < d) : secondOrderConst d s < 0 :=
  (hasSecondOrderTerm (EuclideanSpace.basisFun (Fin d) ℝ).toBasis hs hsd).neg _ hs hsd

end PeriodicRiesz
