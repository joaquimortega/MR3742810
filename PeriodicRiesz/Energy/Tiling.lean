/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Potential.Rescaling
public import PeriodicRiesz.UpperBound

/-!
# Periodic repetition of a configuration

If `Λ'` is a sublattice of `Λ` of index `N`, a configuration of `n` points for `Λ` gives one of
`n N` points for `Λ'`, and `minEnergy_tiling` compares the energies. Consequences:

* `exists_tendsto_excess`: the asymptotic formula (2) holds for each lattice, with a constant that
  could depend on the lattice, if the energies per point are bounded below;
* `HasSecondOrderTerm.le_of_sublattice`: the constant of a sublattice is not larger.

This is step A of `blueprint/M09_SecondOrder.md`.
-/

public section

open MeasureTheory Metric Set Filter Module Topology Asymptotics
open scoped Real

namespace PeriodicRiesz

variable {d : ℕ} {s : ℝ}

/-- The minimal energy without the contribution of the mean of `F_{s,Λ}`,
`ℰ_{s,Λ}(n) - meanConst Λ s n (n - 1)`. -/
@[expose] noncomputable def excess (Λ : Submodule ℤ (Euc d)) (s : ℝ) (n : ℕ) : ℝ :=
  minEnergy Λ s n - meanConst Λ s * (n * (n - 1))

/-- The asymptotic formula (2) in terms of the excess. -/
theorem hasSecondOrderTerm_iff (hs : 0 < s) (hsd : s < d) (Λ : Submodule ℤ (Euc d)) (C : ℝ) :
    HasSecondOrderTerm Λ s C ↔ Tendsto (fun n : ℕ ↦ excess Λ s n / (n : ℝ) ^ (1 + s / d)) atTop
      (𝓝 (C * ZLattice.covolume Λ ^ (-(s / d)))) := by
  have hd : (0 : ℝ) < d := hs.trans hsd
  set K := C * ZLattice.covolume Λ ^ (-(s / d))
  set M := meanConst Λ s
  have h0 : Tendsto (fun n : ℕ ↦ M * (n : ℝ) ^ (-(s / d))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (div_pos hs hd)).comp
      tendsto_natCast_atTop_atTop).const_mul M
  rw [HasSecondOrderTerm, isLittleO_iff_tendsto' ?_]
  · have h1 : (fun n : ℕ ↦ (minEnergy Λ s n - (M * (n : ℝ) ^ 2 + K * (n : ℝ) ^ (1 + s / d))) /
        (n : ℝ) ^ (1 + s / d)) =ᶠ[atTop]
        fun n : ℕ ↦ excess Λ s n / (n : ℝ) ^ (1 + s / d) - K - M * (n : ℝ) ^ (-(s / d)) := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have h2 : (n : ℝ) ^ (-(s / d)) = n / (n : ℝ) ^ (1 + s / d) := by
        rw [Real.rpow_add hn0, Real.rpow_one, Real.rpow_neg hn0.le]
        field_simp
      have : (n : ℝ) ^ (1 + s / d) ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
      rw [h2, excess]
      field_simp
      ring
    rw [tendsto_congr' h1]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h2 := (h.add h0).add_const K
      rw [add_zero, zero_add] at h2
      exact h2.congr fun n ↦ by ring
    · have h2 := (h.sub_const K).sub h0
      rwa [sub_self, sub_zero] at h2
  · filter_upwards [eventually_gt_atTop 0] with n hn h
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    exact absurd h (Real.rpow_pos_of_pos hn0 _).ne'

/-- `ℰ(n) / (n (n - 1))` does not decrease, and the same holds for the excess. -/
theorem excess_div_mono (Λ : Submodule ℤ (Euc d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hd : 0 < d) (hs : 0 < s) {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    excess Λ s m / (m * (m - 1)) ≤ excess Λ s n / (n * (n - 1)) := by
  have h : ∀ k : ℕ, 2 ≤ k →
      excess Λ s k / (k * (k - 1)) = minEnergy Λ s k / (k * (k - 1)) - meanConst Λ s := by
    intro k hk
    have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have h3 : (k : ℝ) * (k - 1) ≠ 0 := (mul_pos (by linarith) (by linarith)).ne'
    rw [excess, sub_div, mul_div_cancel_right₀ _ h3]
  rw [h m hm, h n (hm.trans hmn)]
  exact sub_le_sub_right (minEnergy_div_mono Λ hd hs hm hmn) _

/-! ### Scaling -/

section Scaling

variable {Λ Λ' : Submodule ℤ (Euc d)} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
  [DiscreteTopology Λ'] [IsZLattice ℝ Λ']

/-- The energy of the configuration `c ω` for the lattice `c Λ`. -/
theorem energy_smul (hsd : s < d) {c : ℝ} (hc : 0 < c) (h : ∀ x, c • x ∈ Λ' ↔ x ∈ Λ) {n : ℕ}
    {ω : Fin n → Euc d} (hω : ∀ i j, i ≠ j → ω i - ω j ∉ Λ) :
    energy Λ' s (fun j ↦ c • ω j) - meanConst Λ' s * (n * (n - 1)) =
      c ^ (-s) * (energy Λ s ω - meanConst Λ s * (n * (n - 1))) := by
  have hcard : ∀ (a : ℝ) (k : Fin n), ∑ j with j ≠ k, a = (n - 1) * a := fun a k ↦ by
    rw [Finset.sum_const, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ k),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub k.pos, Nat.cast_one]
  have h1 : energy Λ' s (fun j ↦ c • ω j) = ∑ k : Fin n, ∑ j with j ≠ k,
      (c ^ (-s) * (periodicRiesz Λ s (ω k - ω j)).re +
        (meanConst Λ' s - c ^ (-s) * meanConst Λ s)) := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← smul_sub, re_periodicRiesz_smul hc h (hω _ _ (Finset.mem_filter.1 hj).2.symm) hsd.ne]
    ring
  rw [h1]
  simp only [Finset.sum_add_distrib, hcard, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [energy]
  ring

private lemma excess_smul_le (hs : 0 < s) (hsd : s < d) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, c • x ∈ Λ' ↔ x ∈ Λ) (n : ℕ) : excess Λ' s n ≤ c ^ (-s) * excess Λ s n := by
  have hd : 0 < d := by exact_mod_cast hs.trans hsd
  have := nonempty_admissible Λ hd n
  have hcs : 0 < c ^ (-s) := Real.rpow_pos_of_pos hc _
  rw [← div_le_iff₀' hcs]
  refine le_sub_iff_add_le.2 (le_ciInf fun ω ↦ ?_)
  rw [← le_sub_iff_add_le, div_le_iff₀' hcs, ← energy_smul hsd hc h ω.property]
  refine sub_le_sub_right
    (ciInf_le (bddBelow_energy Λ' hs n) ⟨fun j ↦ c • ω.val j, fun i j hij ↦ ?_⟩) _
  rw [← smul_sub, h]
  exact ω.property i j hij

/-- The excess is homogeneous: `c^{-s}` times that of `Λ` for the lattice `c Λ`. -/
theorem excess_smul (hs : 0 < s) (hsd : s < d) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, c • x ∈ Λ' ↔ x ∈ Λ) (n : ℕ) : excess Λ' s n = c ^ (-s) * excess Λ s n := by
  refine (excess_smul_le hs hsd hc h n).antisymm ?_
  have h1 := excess_smul_le (Λ := Λ') (Λ' := Λ) hs hsd (inv_pos.2 hc)
    (fun x ↦ by rw [← h, smul_inv_smul₀ hc.ne']) n
  rwa [Real.inv_rpow hc.le, inv_mul_eq_div, le_div_iff₀' (Real.rpow_pos_of_pos hc _)] at h1

end Scaling

/-- The constant is the same for the lattices `Λ` and `c Λ`. -/
theorem HasSecondOrderTerm.smul (hs : 0 < s) (hsd : s < d) {b b' : Basis (Fin d) ℝ (Euc d)} {C : ℝ}
    (hC : HasSecondOrderTerm (latticeOf b) s C) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, c • x ∈ latticeOf b' ↔ x ∈ latticeOf b) :
    HasSecondOrderTerm (latticeOf b') s C := by
  have hd : (0 : ℝ) < d := hs.trans hsd
  rw [hasSecondOrderTerm_iff hs hsd] at hC ⊢
  have h1 := hC.const_mul (c ^ (-s))
  have h2 : c ^ (-s) * (C * ZLattice.covolume (latticeOf b) ^ (-(s / d))) =
      C * ZLattice.covolume (latticeOf b') ^ (-(s / d)) := by
    have hV := ZLattice.covolume_pos (latticeOf b)
    rw [covolume_smul hc h, Real.mul_rpow (by positivity) hV.le,
      ← Real.rpow_natCast, ← Real.rpow_mul hc.le, show (d : ℝ) * -(s / d) = -s by field_simp]
    ring
  rw [h2] at h1
  refine h1.congr fun n ↦ ?_
  rw [excess_smul hs hsd hc h, mul_div_assoc]

/-! ### Tiling -/

section Tiling

variable {Λ Λ' : Submodule ℤ (Euc d)} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
  [DiscreteTopology Λ'] [IsZLattice ℝ Λ'] {N : ℕ} {ρ : Fin N → Euc d}

/-- The energy of the configuration of the `n N` points `x_j + ρ_i`. -/
private lemma energy_tiling (hsd : s < d) (hle : Λ' ≤ Λ) (hρ : ∀ i, ρ i ∈ Λ)
    (hinj : ∀ i j, i ≠ j → ρ i - ρ j ∉ Λ') (hsurj : ∀ y ∈ Λ, ∃ i, y - ρ i ∈ Λ') {n : ℕ}
    {ω : Fin n → Euc d} (hω : ∀ i j, i ≠ j → ω i - ω j ∉ Λ) :
    energy Λ' s (fun p : Fin (n * N) ↦
        ω (finProdFinEquiv.symm p).1 + ρ (finProdFinEquiv.symm p).2) =
      N * energy Λ s ω + n * energy Λ' s ρ := by
  set G : Euc d → ℝ := fun x ↦ (periodicRiesz Λ' s x).re with hG
  set F : Euc d → ℝ := fun x ↦ (periodicRiesz Λ s x).re with hF
  have hsd' : (s : ℂ) ≠ d := by exact_mod_cast hsd.ne
  have hFG : ∀ x ∉ Λ, ∑ i, G (x + ρ i) = F x := fun x hx ↦ by
    simp only [hF, hG]
    rw [periodicRiesz_eq_sum hle hρ hinj hsurj hx hsd', Complex.re_sum]
  have h1 : energy Λ' s (fun p : Fin (n * N) ↦
        ω (finProdFinEquiv.symm p).1 + ρ (finProdFinEquiv.symm p).2) =
      ∑ k, ∑ j, ∑ i, ∑ l, if (j, l) ≠ (k, i) then G (ω k + ρ i - (ω j + ρ l)) else 0 := by
    simp only [energy, Finset.sum_filter]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) Finset.sum_comm
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp [hG]
  have h2 : ∀ k j, (∑ i, ∑ l, if (j, l) ≠ (k, i) then G (ω k + ρ i - (ω j + ρ l)) else 0) =
      if j ≠ k then N * F (ω k - ω j) else energy Λ' s ρ := by
    intro k j
    by_cases hjk : j = k
    · subst hjk
      simp [energy, Finset.sum_filter, hG]
    · have hx := hω k j (Ne.symm hjk)
      have h3 : ∀ l, ∑ i, G (ω k + ρ i - (ω j + ρ l)) = F (ω k - ω j) := fun l ↦ by
        have h4 : ω k - ω j + -ρ l ∉ Λ := fun h ↦ hx (by simpa using add_mem h (hρ l))
        have h5 := hFG _ h4
        rw [show F (ω k - ω j + -ρ l) = F (ω k - ω j) by
          simp only [hF, periodicRiesz_add_mem (s : ℂ) (ω k - ω j) (neg_mem (hρ l))]] at h5
        rw [← h5]
        exact Finset.sum_congr rfl fun i _ ↦ by congr 1; abel
      simp only [ne_eq, Prod.mk.injEq, hjk, false_and, not_false_eq_true, ite_true]
      rw [Finset.sum_comm, Finset.sum_congr rfl fun l _ ↦ h3 l]
      simp
  rw [h1]
  simp only [h2]
  have h6 : ∀ k : Fin n, (∑ j, if j ≠ k then N * F (ω k - ω j) else energy Λ' s ρ) =
      N * (∑ j with j ≠ k, F (ω k - ω j)) + energy Λ' s ρ := by
    intro k
    rw [Finset.sum_ite, Finset.mul_sum]
    congr 1
    have : Finset.univ.filter (fun j ↦ ¬ j ≠ k) = {k} := by ext; simp
    rw [this, Finset.sum_singleton]
  simp only [h6, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rfl

/-- The minimal energy of `n N` points for a sublattice `Λ'` of `Λ` of index `N`, with
representatives `ρ_i` of the classes. -/
theorem minEnergy_tiling (hs : 0 < s) (hsd : s < d) (hle : Λ' ≤ Λ) (hρ : ∀ i, ρ i ∈ Λ)
    (hinj : ∀ i j, i ≠ j → ρ i - ρ j ∉ Λ') (hsurj : ∀ y ∈ Λ, ∃ i, y - ρ i ∈ Λ') (n : ℕ) :
    minEnergy Λ' s (n * N) ≤ N * minEnergy Λ s n + n * energy Λ' s ρ := by
  have hd : 0 < d := by exact_mod_cast hs.trans hsd
  have := nonempty_admissible Λ hd n
  have hN : (0 : ℝ) < N := by
    obtain ⟨i, -⟩ := hsurj 0 (zero_mem _)
    exact_mod_cast i.pos
  rw [← sub_le_iff_le_add, ← div_le_iff₀' hN]
  refine le_ciInf fun ω ↦ ?_
  rw [div_le_iff₀' hN, sub_le_iff_le_add, ← energy_tiling hsd hle hρ hinj hsurj ω.property]
  refine ciInf_le (bddBelow_energy Λ' hs (n * N)) ⟨_, fun p q hpq h ↦ hpq ?_⟩
  set k := finProdFinEquiv.symm p
  set j := finProdFinEquiv.symm q
  have h1 : k.1 = j.1 := by
    by_contra hne
    refine ω.property _ _ hne ?_
    have h2 := sub_mem (hle h) (sub_mem (hρ k.2) (hρ j.2))
    convert h2 using 1
    abel
  have h3 : k.2 = j.2 := by
    by_contra hne
    refine hinj _ _ hne ?_
    convert h using 1
    rw [h1]
    abel
  exact finProdFinEquiv.symm.injective (Prod.ext h1 h3)

end Tiling

/-! ### Existence of the limit for each lattice -/

/-- The excess of `n m^d` points, from the tiling with the points of `m⁻¹ Λ`. -/
theorem excess_mul_pow_le (b : Basis (Fin d) ℝ (Euc d)) (hs : 0 < s) (hsd : s < d) {m : ℕ}
    (hm : 0 < m) (n : ℕ) : excess (latticeOf b) s (n * m ^ d) ≤
      (m : ℝ) ^ d * (m : ℝ) ^ s * excess (latticeOf b) s n +
        n * (m : ℝ) ^ d * (((m : ℝ) ^ s - 1) * (epsteinZeta (latticeOf b) s).re) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hmi : 0 < (m : ℝ)⁻¹ := inv_pos.2 hm0
  obtain ⟨ρ, hinj, hρ, hsurj, hE⟩ := exists_energy_division_points b hm hsd
  set b' := b.map (LinearEquiv.smulOfNeZero ℝ (Euc d) (m : ℝ)⁻¹ hmi.ne')
  have h : ∀ x, (m : ℝ)⁻¹ • x ∈ latticeOf b' ↔ x ∈ latticeOf b := map_mem_latticeOf_map b
    (LinearEquiv.smulOfNeZero ℝ (Euc d) (m : ℝ)⁻¹ hmi.ne')
  have h' : ∀ y, y ∈ latticeOf b' ↔ (m : ℝ) • y ∈ latticeOf b := fun y ↦ by
    rw [← h, inv_smul_smul₀ hm0.ne']
  have hle : latticeOf b ≤ latticeOf b' := fun x hx ↦ by
    rw [h', Nat.cast_smul_eq_nsmul]
    exact nsmul_mem hx m
  have h1 := minEnergy_tiling hs hsd hle (fun i ↦ (h' _).2 (hρ i)) hinj
    (fun y hy ↦ hsurj y ((h' _).1 hy)) n
  have h2 := excess_smul hs hsd hmi h n
  have hV := covolume_smul hmi h
  have hM : meanConst (latticeOf b') s = (m : ℝ) ^ d * meanConst (latticeOf b) s := by
    rw [meanConst, meanConst, hV, mul_inv, inv_pow, inv_inv]
    ring
  rw [Real.inv_rpow hm0.le, Real.rpow_neg hm0.le, inv_inv] at h2
  rw [hE] at h1
  have h3 : minEnergy (latticeOf b') s n = (m : ℝ) ^ s * excess (latticeOf b) s n +
      (m : ℝ) ^ d * meanConst (latticeOf b) s * (n * (n - 1)) := by
    rw [← h2, excess, hM]
    ring
  rw [h3] at h1
  rw [excess]
  push_cast at h1 ⊢
  linear_combination h1

/-- An abstract form of the argument: a sequence `g` with `g(n) / (n (n - 1))` nondecreasing, that
is subadditive for the products `n m^d` up to a small error, and `g(n) ≥ B n^q`, has a limit
`g(n) / n^q`. -/
private lemma exists_tendsto_of_tiling {g : ℕ → ℝ} {q r Z B : ℝ} (hd : 0 < d) (hr : 0 < r)
    (hB : ∀ n, 0 < n → B ≤ g n / (n : ℝ) ^ q) (hZ : 0 ≤ Z)
    (hmono : ∀ m n : ℕ, 2 ≤ m → m ≤ n → g m / (m * (m - 1)) ≤ g n / (n * (n - 1)))
    (htile : ∀ n m : ℕ, 0 < n → 0 < m → g (n * m ^ d) ≤
      (g n / (n : ℝ) ^ q + Z * (n : ℝ) ^ (-r)) * ((n * m ^ d : ℕ) : ℝ) ^ q) :
    ∃ L, Tendsto (fun n ↦ g n / (n : ℝ) ^ q) atTop (𝓝 L) := by
  set u : ℕ → ℝ := fun n ↦ g n / (n : ℝ) ^ q + Z * (n : ℝ) ^ (-r) with hu
  have hZn : ∀ n : ℕ, 0 ≤ Z * (n : ℝ) ^ (-r) := fun n ↦
    mul_nonneg hZ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hbdd : BddBelow (range fun n : {n : ℕ // 2 ≤ n} ↦ u n) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hB n (by have := n.property; omega)).trans (le_add_of_nonneg_right (hZn n))
  have : Nonempty {n : ℕ // 2 ≤ n} := ⟨⟨2, le_rfl⟩⟩
  refine ⟨⨅ n : {n : ℕ // 2 ≤ n}, u n, tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩⟩
  · have h1 : Tendsto (fun n : ℕ ↦ Z * (n : ℝ) ^ (-r)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hr).comp tendsto_natCast_atTop_atTop).const_mul Z
    filter_upwards [h1.eventually_lt_const (sub_pos.2 ha), eventually_ge_atTop 2] with n hn hn2
    have h2 := ciInf_le hbdd ⟨n, hn2⟩
    simp only [hu] at h2 hn
    linarith
  · obtain ⟨⟨n₀, hn₀⟩, h1⟩ := exists_lt_of_ciInf_lt ha
    have hn₀' : (0 : ℝ) < n₀ := by exact_mod_cast (by omega : 0 < n₀)
    -- `T_n = n₀ m^d` with `m = ⌈(n / n₀)^{1/d}⌉`
    set y : ℕ → ℝ := fun n ↦ ((n : ℝ) / n₀) ^ (1 / (d : ℝ)) with hy
    set T : ℕ → ℕ := fun n ↦ n₀ * ⌈y n⌉₊ ^ d with hT
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have : ∀ n, 0 ≤ y n := fun n ↦ by positivity
    have hyd : ∀ n, y n ^ d = n / n₀ := fun n ↦ by
      rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hd',
        Real.rpow_one]
    have hytop : Tendsto y atTop atTop :=
      (tendsto_rpow_atTop (by positivity)).comp
        (tendsto_natCast_atTop_atTop.atTop_div_const hn₀')
    have hTn : ∀ n, n ≤ T n := fun n ↦ by
      have h2 : (n : ℝ) ≤ T n := by
        calc (n : ℝ) = n₀ * y n ^ d := by rw [hyd]; field_simp
          _ ≤ n₀ * (⌈y n⌉₊ : ℝ) ^ d := by gcongr; exact Nat.le_ceil _
          _ = T n := by simp [hT]
      exact_mod_cast h2
    have hT1 : Tendsto (fun n ↦ (T n : ℝ) / n) atTop (𝓝 1) := by
      have h2 : Tendsto (fun n ↦ ((⌈y n⌉₊ : ℝ) / y n) ^ d) atTop (𝓝 (1 ^ d)) :=
        ((tendsto_nat_ceil_div_atTop (R := ℝ)).comp hytop).pow d
      rw [one_pow] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : (0 : ℝ) < n := by exact_mod_cast hn
      rw [div_pow, hyd]
      simp only [hT]
      push_cast
      field_simp
    have h2 := (tendsto_ratio_rpow_mul one_pos hT1 (q - 2)).const_mul (u n₀)
    rw [Real.one_rpow, mul_one] at h2
    filter_upwards [h2.eventually_lt_const h1, eventually_ge_atTop 2,
      hytop.eventually_gt_atTop 0] with n h3 hn2 hyn
    have hnq : (0 : ℝ) < (n : ℝ) ^ q := Real.rpow_pos_of_pos (by exact_mod_cast (by omega)) _
    have h4 := le_of_div_mul_sub_one_le (c := 0) (K := u n₀) (q := q) hn2 (hTn n) le_rfl
      (hmono n (T n) hn2 (hTn n)) (by
        rw [zero_mul, zero_add]
        exact htile n₀ _ (by omega) (Nat.ceil_pos.2 hyn))
    rw [zero_mul, zero_add, mul_left_comm] at h4
    exact ((div_le_iff₀' hnq).2 h4).trans_lt h3

/-- The asymptotic formula (2) for one lattice, with a constant that could depend on it, if the
excess is bounded below. -/
theorem exists_tendsto_excess (b : Basis (Fin d) ℝ (Euc d)) (hs : 0 < s) (hsd : s < d) {B : ℝ}
    (hB : ∀ n : ℕ, 0 < n → B ≤ excess (latticeOf b) s n / (n : ℝ) ^ (1 + s / d)) :
    ∃ L, Tendsto (fun n : ℕ ↦ excess (latticeOf b) s n / (n : ℝ) ^ (1 + s / d)) atTop (𝓝 L) := by
  have hd : 0 < d := by exact_mod_cast hs.trans hsd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set ζ := (epsteinZeta (latticeOf b) s).re
  refine exists_tendsto_of_tiling (r := s / d) hd (div_pos hs hd') hB (abs_nonneg ζ)
    (fun m n hm hmn ↦ excess_div_mono _ hd hs hm hmn) fun n m hn hm ↦ ?_
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine (excess_mul_pow_le b hs hsd hm n).trans ?_
  have h1 : ((n * m ^ d : ℕ) : ℝ) ^ (1 + s / d) =
      (n : ℝ) ^ (1 + s / d) * ((m : ℝ) ^ d * (m : ℝ) ^ s) := by
    push_cast
    rw [Real.mul_rpow hn0.le (by positivity), ← Real.rpow_natCast (m : ℝ) d,
      ← Real.rpow_mul hm0.le, ← Real.rpow_add hm0]
    congr 2
    field_simp
  have h2 : (n : ℝ) ^ (-(s / d)) * (n : ℝ) ^ (1 + s / d) = n := by
    rw [← Real.rpow_add hn0, show -(s / d) + (1 + s / d) = 1 by ring, Real.rpow_one]
  have h3 : (excess (latticeOf b) s n / (n : ℝ) ^ (1 + s / d) + |ζ| * (n : ℝ) ^ (-(s / d))) *
      ((n : ℝ) ^ (1 + s / d) * ((m : ℝ) ^ d * (m : ℝ) ^ s)) =
      (m : ℝ) ^ d * (m : ℝ) ^ s * excess (latticeOf b) s n +
        n * (m : ℝ) ^ d * ((m : ℝ) ^ s * |ζ|) := by
    have h4 : (n : ℝ) ^ (1 + s / d) ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
    calc _ = excess (latticeOf b) s n / (n : ℝ) ^ (1 + s / d) * (n : ℝ) ^ (1 + s / d) *
          ((m : ℝ) ^ d * (m : ℝ) ^ s) + ((n : ℝ) ^ (-(s / d)) * (n : ℝ) ^ (1 + s / d)) *
            ((m : ℝ) ^ d * ((m : ℝ) ^ s * |ζ|)) := by ring
      _ = _ := by
        rw [h2, div_mul_cancel₀ _ h4]
        ring
  rw [h1, h3]
  have h5 : 1 ≤ (m : ℝ) ^ s := Real.one_le_rpow (by exact_mod_cast hm) hs.le
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
  nlinarith [mul_le_mul_of_nonneg_left (le_abs_self ζ) (sub_nonneg.2 h5), abs_nonneg ζ]

/-- The constant of a sublattice `Λ'` of `Λ` is not larger than the constant of `Λ`. -/
theorem HasSecondOrderTerm.le_of_sublattice {Λ Λ' : Submodule ℤ (Euc d)} [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] [DiscreteTopology Λ'] [IsZLattice ℝ Λ'] (hs : 0 < s) (hsd : s < d) {C C' : ℝ}
    (hC : HasSecondOrderTerm Λ s C) (hC' : HasSecondOrderTerm Λ' s C') (hle : Λ' ≤ Λ) {N : ℕ}
    {ρ : Fin N → Euc d} (hρ : ∀ i, ρ i ∈ Λ) (hinj : ∀ i j, i ≠ j → ρ i - ρ j ∉ Λ')
    (hsurj : ∀ y ∈ Λ, ∃ i, y - ρ i ∈ Λ') : C' ≤ C := by
  have hd : (0 : ℝ) < d := hs.trans hsd
  have hN : 0 < N := by
    obtain ⟨i, -⟩ := hsurj 0 (zero_mem _)
    exact i.pos
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hV := ZLattice.covolume_pos Λ
  have hV' := covolume_eq_mul hle hρ hinj hsurj
  have hM : N * meanConst Λ' s = meanConst Λ s := by
    rw [meanConst, meanConst, hV', mul_inv]
    field_simp
  rw [hasSecondOrderTerm_iff hs hsd] at hC hC'
  set q := 1 + s / d with hq
  set D := energy Λ' s ρ - meanConst Λ' s * (N * (N - 1))
  -- the inequality for `n` points
  have h1 : ∀ n : ℕ, excess Λ' s (n * N) ≤ N * excess Λ s n + n * D := by
    intro n
    have h := minEnergy_tiling hs hsd hle hρ hinj hsurj n
    simp only [excess, D, ← hM]
    push_cast
    linear_combination h
  have h2 : Tendsto (fun n : ℕ ↦ n * N) atTop atTop := tendsto_id.atTop_mul_const' hN
  have h3 := (hC'.comp h2).mul_const ((N : ℝ) ^ q)
  have h4 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(s / d)) * D) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (div_pos hs hd)).comp
      tendsto_natCast_atTop_atTop).mul_const D
  have h5 := le_of_tendsto_of_tendsto h3 ((hC.const_mul (N : ℝ)).add h4) (by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h6 : (0 : ℝ) < (n : ℝ) ^ q := Real.rpow_pos_of_pos hn0 _
    have h7 : (n : ℝ) ^ (-(s / d)) = n / (n : ℝ) ^ q := by
      rw [eq_div_iff h6.ne', ← Real.rpow_add hn0, hq, show -(s / d) + (1 + s / d) = 1 by ring,
        Real.rpow_one]
    have h8 : (0 : ℝ) < (N : ℝ) ^ q := Real.rpow_pos_of_pos hN0 _
    simp only [Function.comp_apply]
    push_cast
    rw [Real.mul_rpow hn0.le hN0.le, h7, div_mul_eq_mul_div, mul_div_mul_right _ _ h8.ne',
      ← mul_div_assoc, div_mul_eq_mul_div, ← add_div]
    exact div_le_div_of_nonneg_right (h1 n) h6.le)
  rw [add_zero, hV', Real.mul_rpow hN0.le hV.le] at h5
  have h9 : (N : ℝ) ^ (-(s / d)) * (N : ℝ) ^ q = N := by
    rw [← Real.rpow_add hN0, hq, show -(s / d) + (1 + s / d) = 1 by ring, Real.rpow_one]
  have h10 : (0 : ℝ) < N * ZLattice.covolume Λ ^ (-(s / d)) :=
    mul_pos hN0 (Real.rpow_pos_of_pos hV _)
  refine le_of_mul_le_mul_right ?_ h10
  linear_combination h5 - C' * ZLattice.covolume Λ ^ (-(s / d)) * h9

end PeriodicRiesz
