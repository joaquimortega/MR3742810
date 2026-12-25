/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Energy.Stability
public import PeriodicRiesz.Energy.Tiling

/-!
# The stability of the energy for a large number of points

The stability inequality `exists_energy_map_le` is applied to the lattices `n^{1/d} Λ`, with one
point per volume `|Λ|`, and `n → ∞`. Consequences:

* `exists_hasSecondOrderTerm`: the asymptotic formula (2) for each lattice, with a constant that
  could depend on the lattice;
* `HasSecondOrderTerm.le_of_near`: if there are lattices with the constant `C` and lattices with the
  constant `C'` that are the images of each other by linear maps as near to isometries as we want,
  then `C' ≤ C`.

These are the steps C5, C6 and C7 of `blueprint/M09_SecondOrder.md`.
-/

public section

open MeasureTheory Metric Set Filter Module Topology Asymptotics
open scoped Real

namespace PeriodicRiesz

variable {d : ℕ} {s : ℝ}

/-! ### The long range part at the origin for large lattices -/

private lemma near_mul_le (hs : 0 < s) {c r : ℝ} (hc : 1 ≤ c) (hr : 0 < r) :
    near s (c * r) ≤ Real.exp (-((c ^ 2 - 1) * r ^ 2)) * near s r := by
  have := Real.Gamma_pos_of_pos (half_pos hs)
  have hc2 : 0 ≤ c ^ 2 - 1 := by linarith [one_le_pow₀ hc (n := 2)]
  have hint {ρ : ℝ} (hρ : 0 < ρ) : IntegrableOn (fun t ↦ Real.exp (-(ρ ^ 2 * t)) *
      (t ^ (s / 2 - 1) / Real.Gamma (s / 2))) (Ioi 1) := by
    have h := (integrableOn_exp_neg_sq_mul_rpow_Ioi hρ.ne' (s / 2 - 1)).div_const
      (Real.Gamma (s / 2))
    simp only [mul_div_assoc] at h
    exact h
  rw [near, near, ← integral_const_mul]
  refine setIntegral_mono_on (hint (by positivity)) ((hint hr).const_mul _) measurableSet_Ioi
    fun t ht ↦ ?_
  have ht1 : (1 : ℝ) < t := ht
  have : (0 : ℝ) < t := by linarith
  rw [← mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
  nlinarith [mul_nonneg (mul_nonneg hc2 (sq_nonneg r)) (by linarith : 0 ≤ t - 1)]

/-- The value of `farMean` for the lattice `c Λ`, in terms of `Λ`. -/
noncomputable def farMeanSmul (Λ : Submodule ℤ (Euc d)) (s c : ℝ) : ℝ :=
  c ^ (-s) * (epsteinZeta Λ s).re - ∑' v : {v : Λ // v ≠ 0}, near s (c * ‖(v : Euc d)‖) +
    (Real.Gamma (s / 2 + 1))⁻¹ + meanConst Λ s * (c ^ d)⁻¹

private lemma farMean_eq (Λ : Submodule ℤ (Euc d)) (s : ℝ) :
    farMean Λ s = (epsteinZeta Λ s).re - ∑' v : {v : Λ // v ≠ 0}, near s ‖(v : Euc d)‖ +
      (Real.Gamma (s / 2 + 1))⁻¹ + meanConst Λ s := by
  have h1 : (Complex.Gamma ((s : ℂ) / 2 + 1))⁻¹ = (((Real.Gamma (s / 2 + 1))⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv, ← Complex.Gamma_ofReal]
    push_cast
    rfl
  have h2 : epsteinZeta Λ s = ((∑' v : {v : Λ // v ≠ 0}, near s ‖(v : Euc d)‖ + farMean Λ s -
      (Real.Gamma (s / 2 + 1))⁻¹ - meanConst Λ s : ℝ) : ℂ) := by
    have h3 := meanTerm_ofReal Λ s
    rw [meanTerm] at h3
    rw [epsteinZeta, h1, h3, farMean]
    simp only [nearTerm_eq_near, farTerm_eq_far]
    push_cast
    rfl
  rw [h2, Complex.ofReal_re]
  ring

theorem farMean_smul (hsd : s < d) {b b' : Basis (Fin d) ℝ (Euc d)} {c : ℝ} (hc : 0 < c)
    (h : ∀ x, c • x ∈ latticeOf b' ↔ x ∈ latticeOf b) :
    farMean (latticeOf b') s = farMeanSmul (latticeOf b) s c := by
  have h1 : (c : ℂ) ^ (-(s : ℂ)) = ((c ^ (-s) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hc.le, Complex.ofReal_neg]
  have h2 : (epsteinZeta (latticeOf b') s).re =
      c ^ (-s) * (epsteinZeta (latticeOf b) s).re := by
    rw [epsteinZeta_smul hc h (by exact_mod_cast hsd.ne), h1, Complex.re_ofReal_mul]
  let e₀ := mapEquiv (LinearEquiv.smulOfNeZero ℝ (Euc d) c hc.ne') h
  have he₀ : ∀ v : latticeOf b, ((e₀ v : latticeOf b') : Euc d) = c • (v : Euc d) := fun _ ↦ rfl
  let e : {v : latticeOf b // v ≠ 0} ≃ {v : latticeOf b' // v ≠ 0} := e₀.subtypeEquiv fun v ↦ by
    rw [ne_eq, ne_eq, ← Subtype.coe_inj, ← Subtype.coe_inj, he₀, ZeroMemClass.coe_zero,
      ZeroMemClass.coe_zero, smul_eq_zero_iff_right hc.ne']
  have h3 : ∑' v : {v : latticeOf b' // v ≠ 0}, near s ‖(v : Euc d)‖ =
      ∑' v : {v : latticeOf b // v ≠ 0}, near s (c * ‖(v : Euc d)‖) := by
    rw [← e.tsum_eq]
    refine tsum_congr fun v ↦ ?_
    change near s ‖c • ((v : latticeOf b) : Euc d)‖ = _
    rw [norm_smul, Real.norm_of_nonneg hc.le]
  have h4 : meanConst (latticeOf b') s = meanConst (latticeOf b) s * (c ^ d)⁻¹ := by
    rw [meanConst, meanConst, covolume_smul hc h, mul_inv]
    ring
  rw [farMean_eq, h2, h3, h4, farMeanSmul]

/-- `b_{cΛ} → 1 / Γ(s/2 + 1)` as `c → ∞`. -/
theorem tendsto_farMeanSmul (hs : 0 < s) (hsd : s < d) (Λ : Submodule ℤ (Euc d))
    [DiscreteTopology Λ] :
    Tendsto (farMeanSmul Λ s) atTop (𝓝 (Real.Gamma (s / 2 + 1))⁻¹) := by
  have hd : d ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero] at hsd
    linarith
  have hsum : Summable fun v : {v : Λ // v ≠ 0} ↦ near s ‖(v : Euc d)‖ := by
    have := (summable_near Λ s 0).subtype fun v ↦ v ≠ 0
    simpa [Function.comp_def] using this
  have h1 : Tendsto (fun c : ℝ ↦ ∑' v : {v : Λ // v ≠ 0}, near s (c * ‖(v : Euc d)‖)) atTop
      (𝓝 (∑' _ : {v : Λ // v ≠ 0}, 0)) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun v ↦ ?_) ?_
    · have hv : 0 < ‖(v : Euc d)‖ := (norm_nonneg _).lt_of_ne' (norm_coe_ne_zero v)
      have h2 : Tendsto (fun c : ℝ ↦ Real.exp (-((c ^ 2 - 1) * ‖(v : Euc d)‖ ^ 2)) *
          near s ‖(v : Euc d)‖) atTop (𝓝 (0 * near s ‖(v : Euc d)‖)) := by
        refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_).mul_const _
        exact (tendsto_atTop_add_const_right _ (-1)
          (tendsto_pow_atTop two_ne_zero)).atTop_mul_const (by positivity)
      rw [zero_mul] at h2
      refine squeeze_zero' (Eventually.of_forall fun c ↦ near_nonneg hs _) ?_ h2
      filter_upwards [eventually_ge_atTop 1] with c hc using near_mul_le hs hc hv
    · filter_upwards [eventually_ge_atTop 1] with c hc v
      have hv : 0 < ‖(v : Euc d)‖ := (norm_nonneg _).lt_of_ne' (norm_coe_ne_zero v)
      rw [Real.norm_of_nonneg (near_nonneg hs _)]
      exact near_anti hs hv (le_mul_of_one_le_left hv.le hc)
  rw [tsum_zero] at h1
  have h3 : Tendsto (fun c : ℝ ↦ meanConst Λ s * (c ^ d)⁻¹) atTop (𝓝 (meanConst Λ s * 0)) :=
    ((tendsto_pow_atTop hd).inv_tendsto_atTop).const_mul _
  have h4 := ((((tendsto_rpow_neg_atTop hs).mul_const (epsteinZeta Λ s).re).sub h1).add_const
    (Real.Gamma (s / 2 + 1))⁻¹).add h3
  rw [show farMeanSmul Λ s = fun c ↦ c ^ (-s) * (epsteinZeta Λ s).re -
    ∑' v : {v : Λ // v ≠ 0}, near s (c * ‖(v : Euc d)‖) + (Real.Gamma (s / 2 + 1))⁻¹ +
      meanConst Λ s * (c ^ d)⁻¹ from rfl]
  simpa using h4

/-! ### The lattices with `n` points -/

section Dilation

variable (hs : 0 < s) (hsd : s < d) (b : Basis (Fin d) ℝ (Euc d))

private lemma tendsto_dilation (hd : 0 < d) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / (d : ℝ))) atTop atTop :=
  (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop

/-- The energy per point for the lattice `c Λ`, `c^d = a n`, in terms of the excess for `Λ`. -/
private lemma energy_dilation (hsd : s < d) {b b' : Basis (Fin d) ℝ (Euc d)} {c a : ℝ} (hc : 0 < c)
    (h : ∀ x, c • x ∈ latticeOf b' ↔ x ∈ latticeOf b) {n : ℕ} (hn : 0 < n) (hcd : c ^ d = a * n)
    {ω : Fin n → Euc d} (hω : ∀ i j, i ≠ j → ω i - ω j ∉ latticeOf b) :
    energy (latticeOf b') s (fun j ↦ c • ω j) =
      c ^ (-s) * (energy (latticeOf b) s ω - meanConst (latticeOf b) s * (n * (n - 1))) +
        a⁻¹ * meanConst (latticeOf b) s * (n - 1) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h4 : meanConst (latticeOf b') s = a⁻¹ * (n : ℝ)⁻¹ * meanConst (latticeOf b) s := by
    rw [meanConst, meanConst, covolume_smul hc h, mul_inv, hcd, mul_inv]
    ring
  have h1 := energy_smul hsd hc h hω
  rw [h4] at h1
  have h2 : a⁻¹ * (n : ℝ)⁻¹ * meanConst (latticeOf b) s * (n * (n - 1)) =
      a⁻¹ * meanConst (latticeOf b) s * (n - 1) := by field_simp
  rw [h2] at h1
  linear_combination h1

private lemma dilation_pow (hd : 0 < d) (n : ℕ) : ((n : ℝ) ^ (1 / (d : ℝ))) ^ d = 1 * n := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), one_div_mul_cancel hd',
    Real.rpow_one, one_mul]

private lemma dilation_rpow_div {n : ℕ} (hn : 0 < n) :
    ((n : ℝ) ^ (1 / (d : ℝ))) ^ (-s) / n = ((n : ℝ) ^ (1 + s / d))⁻¹ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.rpow_mul hn0.le, ← Real.rpow_neg hn0.le,
    show -(1 + s / d) = 1 / (d : ℝ) * -s - 1 by ring, Real.rpow_sub_one hn0.ne']

/-- The scaled basis. -/
private lemma smul_mem_map_iff (b : Basis (Fin d) ℝ (Euc d)) {c : ℝ} (hc : c ≠ 0) (x : Euc d) :
    c • x ∈ latticeOf (b.map (LinearEquiv.smulOfNeZero ℝ (Euc d) c hc)) ↔ x ∈ latticeOf b :=
  map_mem_latticeOf_map b (LinearEquiv.smulOfNeZero ℝ (Euc d) c hc) x

include hs hsd in
/-- The asymptotic formula (2) for each lattice, with a constant that could depend on it. -/
theorem exists_hasSecondOrderTerm : ∃ C, HasSecondOrderTerm (latticeOf b) s C := by
  have hd : 0 < d := by exact_mod_cast hs.trans hsd
  set Λ := latticeOf b
  have hbdd := ((tendsto_farMeanSmul hs hsd Λ).comp (tendsto_dilation hd)).bddAbove_range
  obtain ⟨B, hB⟩ := hbdd
  have hM : 0 ≤ meanConst Λ s := by
    have := Real.Gamma_pos_of_pos (half_pos hs)
    have := sub_pos.2 hsd
    have := ZLattice.covolume_pos Λ
    rw [meanConst]
    positivity
  have hbelow : ∀ n : ℕ, 0 < n →
      -(B + meanConst Λ s) ≤ excess Λ s n / (n : ℝ) ^ (1 + s / d) := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    set c : ℝ := (n : ℝ) ^ (1 / (d : ℝ)) with hc
    have hc0 : 0 < c := Real.rpow_pos_of_pos hn0 _
    have hcs : 0 < c ^ (-s) := Real.rpow_pos_of_pos hc0 _
    have hmem := smul_mem_map_iff b hc0.ne'
    have hBn : farMeanSmul Λ s c ≤ B := hB ⟨n, rfl⟩
    have := nonempty_admissible Λ hd n
    have h1 : -(n * (B + meanConst Λ s)) / c ^ (-s) ≤ excess Λ s n := by
      refine le_sub_iff_add_le.2 (le_ciInf fun ω ↦ ?_)
      rw [← le_sub_iff_add_le, div_le_iff₀' hcs]
      have h2 := neg_mul_farMean_le_energy
        (latticeOf (b.map (LinearEquiv.smulOfNeZero ℝ (Euc d) c hc0.ne'))) hs
        (fun j ↦ c • ω.val j)
      rw [energy_dilation hsd hc0 hmem hn (dilation_pow hd n) ω.property,
        farMean_smul hsd hc0 hmem, inv_one, one_mul] at h2
      have h3 := mul_le_mul_of_nonneg_left hBn hn0.le
      linear_combination h2 + h3 + hM
    rw [div_eq_mul_inv, ← dilation_rpow_div hn, ← hc, mul_div_assoc']
    rw [div_le_iff₀ hcs] at h1
    rw [le_div_iff₀ hn0]
    linear_combination h1
  obtain ⟨L, hL⟩ := exists_tendsto_excess b hs hsd hbelow
  have hV := ZLattice.covolume_pos Λ
  refine ⟨L / ZLattice.covolume Λ ^ (-(s / d)), (hasSecondOrderTerm_iff hs hsd _ _).2 ?_⟩
  rwa [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hV _).ne']

/-- The stability inequality for the lattices `n^{1/d} Λ`, divided by the number `n` of points. -/
private lemma exists_excess_le (hs : 0 < s) (hsd : s < d) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (b b' : Basis (Fin d) ℝ (Euc d)) (A : Euc d ≃ₗ[ℝ] Euc d) (l μ : ℝ), 1 ≤ l →
      l ^ 2 ≤ 2 → l ^ s ≤ μ →
      ZLattice.covolume (latticeOf b) / ZLattice.covolume (latticeOf b') ≤ μ →
      (∀ x, A x ∈ latticeOf b' ↔ x ∈ latticeOf b) → (∀ x, ‖A x‖ ≤ ‖x‖) →
      (∀ x, ‖x‖ / l ≤ ‖A x‖) → ∀ n : ℕ, 0 < n →
      excess (latticeOf b') s n / (n : ℝ) ^ (1 + s / d) +
          meanConst (latticeOf b') s * (1 - (n : ℝ)⁻¹) +
            farMeanSmul (latticeOf b') s ((n : ℝ) ^ (1 / (d : ℝ))) ≤
        (μ + K * (l ^ 2 - 1) * 2 ^ s) * (excess (latticeOf b) s n / (n : ℝ) ^ (1 + s / d)) +
          μ * (meanConst (latticeOf b) s * (1 - (n : ℝ)⁻¹) +
            farMeanSmul (latticeOf b) s ((n : ℝ) ^ (1 / (d : ℝ)))) +
          K * (l ^ 2 - 1) * (2 ^ d * meanConst (latticeOf b) s * (1 - (n : ℝ)⁻¹) +
            farMeanSmul (latticeOf b) s (1 / 2 * (n : ℝ) ^ (1 / (d : ℝ)))) := by
  obtain ⟨K, hK0, hK⟩ := exists_energy_map_le hs
  refine ⟨K, hK0, fun b b' A l μ hl hl2 hμ hμ' hA hA1 hAl n hn ↦ ?_⟩
  have hd : 0 < d := by exact_mod_cast hs.trans hsd
  set Λ := latticeOf b
  set Λ' := latticeOf b'
  set M := meanConst Λ s
  set M' := meanConst Λ' s
  set k := K * (l ^ 2 - 1)
  have hk0 : 0 ≤ k := mul_nonneg hK0 (by linarith [one_le_pow₀ hl (n := 2)])
  have hμ0 : 0 < μ := (Real.rpow_pos_of_pos (by linarith) _).trans_le hμ
  have : (0 : ℝ) < 2 ^ s := by positivity
  set c : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (1 / (d : ℝ))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hc0 : 0 < c n := Real.rpow_pos_of_pos hn0 _
  have hcs : 0 < c n ^ (-s) := Real.rpow_pos_of_pos hc0 _
  have hh0 : 0 < 1 / 2 * c n := by positivity
  have hcd : c n ^ d = 1 * n := dilation_pow hd n
  have hhd : (1 / 2 * c n) ^ d = (1 / 2) ^ d * n := by rw [mul_pow, hcd, one_mul]
  have hhs : (1 / 2 * c n) ^ (-s) = 2 ^ s * c n ^ (-s) := by
    rw [Real.mul_rpow (by norm_num) hc0.le, one_div, Real.inv_rpow (by norm_num),
      Real.rpow_neg (by norm_num), inv_inv]
  set b₁ := b.map (LinearEquiv.smulOfNeZero ℝ (Euc d) (c n) hc0.ne')
  set b₁' := b'.map (LinearEquiv.smulOfNeZero ℝ (Euc d) (c n) hc0.ne')
  set b₂ := b.map (LinearEquiv.smulOfNeZero ℝ (Euc d) (1 / 2 * c n) hh0.ne')
  have h₁ : ∀ x, c n • x ∈ latticeOf b₁ ↔ x ∈ Λ := smul_mem_map_iff b hc0.ne'
  have h₁' : ∀ x, c n • x ∈ latticeOf b₁' ↔ x ∈ Λ' := smul_mem_map_iff b' hc0.ne'
  have h₂ : ∀ x, (1 / 2 * c n) • x ∈ latticeOf b₂ ↔ x ∈ Λ := smul_mem_map_iff b hh0.ne'
  have hinv : ∀ x : Euc d, c n • (c n)⁻¹ • x = x := fun x ↦ smul_inv_smul₀ hc0.ne' x
  have hA' : ∀ x, A x ∈ latticeOf b₁' ↔ x ∈ latticeOf b₁ := fun x ↦ by
    rw [← hinv x, map_smul, h₁', h₁, hA]
  have hhalf : ∀ x, (1 / 2 : ℝ) • x ∈ latticeOf b₂ ↔ x ∈ latticeOf b₁ := fun x ↦ by
    rw [← hinv x, h₁, ← mul_smul, h₂]
  have hVV : ZLattice.covolume (latticeOf b₁) / ZLattice.covolume (latticeOf b₁') ≤ μ := by
    rw [covolume_smul hc0 h₁, covolume_smul hc0 h₁', mul_div_mul_left _ _ (pow_pos hc0 d).ne']
    exact hμ'
  have hα : 0 < c n ^ (-s) * (μ + k * 2 ^ s) := by positivity
  have := nonempty_admissible Λ hd n
  set β : ℝ := μ * (M * (n - 1) + n * farMeanSmul Λ s (c n)) +
    k * (2 ^ d * M * (n - 1) + n * farMeanSmul Λ s (1 / 2 * c n)) -
      M' * (n - 1) - n * farMeanSmul Λ' s (c n) with hβ
  have h3 : (c n ^ (-s) * excess Λ' s n - β) / (c n ^ (-s) * (μ + k * 2 ^ s)) ≤
      excess Λ s n := by
    refine le_sub_iff_add_le.2 (le_ciInf fun ω ↦ ?_)
    rw [← le_sub_iff_add_le, div_le_iff₀' hα]
    have hω₁ : ∀ i j, i ≠ j → c n • ω.val i - c n • ω.val j ∉ latticeOf b₁ := fun i j hij ↦ by
      rw [← smul_sub, h₁]
      exact ω.property i j hij
    have hω' : ∀ i j, i ≠ j → A (ω.val i) - A (ω.val j) ∉ Λ' := fun i j hij ↦ by
      rw [← map_sub, hA]
      exact ω.property i j hij
    have h4 := hK d (latticeOf b₁) (latticeOf b₁') (latticeOf b₂) A l μ hl hl2 hμ hVV hA' hhalf
      hA1 hAl n (fun j ↦ c n • ω.val j) hω₁
    simp only [map_smul, ← mul_smul] at h4
    rw [energy_dilation hsd hc0 h₁' hn hcd hω', energy_dilation hsd hc0 h₁ hn hcd ω.property,
      energy_dilation hsd hh0 h₂ hn hhd ω.property, farMean_smul hsd hc0 h₁,
      farMean_smul hsd hc0 h₁', farMean_smul hsd hh0 h₂, hhs, inv_one, one_mul, one_mul,
      ← inv_pow, one_div, inv_inv] at h4
    have h5 : excess Λ' s n ≤
        energy Λ' s (fun j ↦ A (ω.val j)) - meanConst Λ' s * (n * (n - 1)) :=
      sub_le_sub_right (ciInf_le (bddBelow_energy Λ' hs n) ⟨fun j ↦ A (ω.val j), hω'⟩) _
    have h6 := mul_le_mul_of_nonneg_left h5 hcs.le
    rw [hβ, one_div]
    linear_combination h4 + h6
  rw [div_le_iff₀' hα] at h3
  have : (n : ℝ)⁻¹ * n = 1 := inv_mul_cancel₀ hn0.ne'
  have h8 : ((n : ℝ) ^ (1 + s / d))⁻¹ = (n : ℝ)⁻¹ * c n ^ (-s) := by
    rw [← dilation_rpow_div hn, div_eq_inv_mul]
  have h9 := mul_le_mul_of_nonneg_left h3 (inv_pos.2 hn0).le
  rw [div_eq_mul_inv (excess Λ' s n), div_eq_mul_inv (excess Λ s n), h8]
  have h10 : (n : ℝ)⁻¹ * β = μ * (M * (1 - (n : ℝ)⁻¹) + farMeanSmul Λ s (c n)) +
      k * (2 ^ d * M * (1 - (n : ℝ)⁻¹) + farMeanSmul Λ s (1 / 2 * c n)) -
        M' * (1 - (n : ℝ)⁻¹) - farMeanSmul Λ' s (c n) := by
    rw [hβ]
    field_simp
  linear_combination h9 + h10

/-- The stability inequality in the limit `n → ∞`. Here `L = C |Λ|^{-s/d}`, `L' = C' |Λ'|^{-s/d}`
are the limits of the excess and `b_∞ = 1 / Γ(s/2 + 1)`. -/
theorem exists_limit_le (hs : 0 < s) (hsd : s < d) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (b b' : Basis (Fin d) ℝ (Euc d)) (A : Euc d ≃ₗ[ℝ] Euc d) (l μ L L' : ℝ), 1 ≤ l →
      l ^ 2 ≤ 2 → l ^ s ≤ μ →
      ZLattice.covolume (latticeOf b) / ZLattice.covolume (latticeOf b') ≤ μ →
      (∀ x, A x ∈ latticeOf b' ↔ x ∈ latticeOf b) → (∀ x, ‖A x‖ ≤ ‖x‖) →
      (∀ x, ‖x‖ / l ≤ ‖A x‖) →
      Tendsto (fun n : ℕ ↦ excess (latticeOf b) s n / (n : ℝ) ^ (1 + s / d)) atTop (𝓝 L) →
      Tendsto (fun n : ℕ ↦ excess (latticeOf b') s n / (n : ℝ) ^ (1 + s / d)) atTop (𝓝 L') →
      L' + meanConst (latticeOf b') s + (Real.Gamma (s / 2 + 1))⁻¹ ≤
        (μ + K * (l ^ 2 - 1) * 2 ^ s) * L +
          μ * (meanConst (latticeOf b) s + (Real.Gamma (s / 2 + 1))⁻¹) +
          K * (l ^ 2 - 1) * (2 ^ d * meanConst (latticeOf b) s + (Real.Gamma (s / 2 + 1))⁻¹) := by
  obtain ⟨K, hK0, hK⟩ := exists_excess_le hs hsd
  refine ⟨K, hK0, fun b b' A l μ L L' hl hl2 hμ hμ' hA hA1 hAl hL hL' ↦ ?_⟩
  have hd : 0 < d := by exact_mod_cast hs.trans hsd
  set Λ := latticeOf b
  set Λ' := latticeOf b'
  set M := meanConst Λ s
  set M' := meanConst Λ' s
  set k := K * (l ^ 2 - 1)
  set c : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (1 / (d : ℝ))
  have hct : Tendsto c atTop atTop := tendsto_dilation hd
  have hinv : Tendsto (fun n : ℕ ↦ 1 - (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
  have hf := (tendsto_farMeanSmul hs hsd Λ).comp hct
  have hf' := (tendsto_farMeanSmul hs hsd Λ').comp hct
  have hfh := (tendsto_farMeanSmul hs hsd Λ).comp
    (hct.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  have h11 := le_of_tendsto_of_tendsto ((hL'.add (hinv.const_mul M')).add hf')
    (((hL.const_mul (μ + k * 2 ^ s)).add (((hinv.const_mul M).add hf).const_mul μ)).add
      (((hinv.const_mul (2 ^ d * M)).add hfh).const_mul k))
    (by filter_upwards [eventually_gt_atTop 0] with n hn using
      hK b b' A l μ hl hl2 hμ hμ' hA hA1 hAl n hn)
  simpa only [mul_one] using h11

/-- If there are lattices with the constant `C` and lattices with the constant `C'` that are the
images of each other by linear maps as near to isometries as we want, then `C' ≤ C`. -/
theorem HasSecondOrderTerm.le_of_near (hs : 0 < s) (hsd : s < d) {C C' V : ℝ} (hV : 0 < V)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (b b' : Basis (Fin d) ℝ (Euc d)) (A : Euc d ≃ₗ[ℝ] Euc d) (l : ℝ),
      HasSecondOrderTerm (latticeOf b) s C ∧ HasSecondOrderTerm (latticeOf b') s C' ∧
      (∀ x, A x ∈ latticeOf b' ↔ x ∈ latticeOf b) ∧ (∀ x, ‖A x‖ ≤ ‖x‖) ∧
      (∀ x, ‖x‖ / l ≤ ‖A x‖) ∧ 1 ≤ l ∧ l < 1 + ε ∧
      |ZLattice.covolume (latticeOf b) - V| < ε ∧ |ZLattice.covolume (latticeOf b') - V| < ε) :
    C' ≤ C := by
  obtain ⟨K, -, hK⟩ := exists_limit_le hs hsd
  have hε : ∀ q : ℕ, (0 : ℝ) < 1 / ((q : ℝ) + 1) := fun q ↦ by positivity
  choose b b' A l hC hC' hA hA1 hAl hl hlε hv hv' using fun q : ℕ ↦ h _ (hε q)
  have h0 : Tendsto (fun q : ℕ ↦ 1 / ((q : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlt : Tendsto l atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h0.const_add 1) hl fun q ↦ (hlε q).le
  have hvt {v : ℕ → ℝ} (hv : ∀ q : ℕ, |v q - V| < 1 / ((q : ℝ) + 1)) : Tendsto v atTop (𝓝 V) :=
    tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun q ↦ (hv q).le) h0)
  set v : ℕ → ℝ := fun q ↦ ZLattice.covolume (latticeOf (b q))
  set v' : ℕ → ℝ := fun q ↦ ZLattice.covolume (latticeOf (b' q))
  have h1 : Tendsto v atTop (𝓝 V) := hvt hv
  have h1' : Tendsto v' atTop (𝓝 V) := hvt hv'
  set μ : ℕ → ℝ := fun q ↦ max (l q ^ s) (v q / v' q)
  have hμt : Tendsto μ atTop (𝓝 1) := by
    have h2 := (hlt.rpow_const (p := s) (.inl one_ne_zero)).max (h1.div h1' hV.ne')
    simpa [hV.ne'] using h2
  have hl2t : Tendsto (fun q ↦ l q ^ 2) atTop (𝓝 1) := by simpa using hlt.pow 2
  set κ : ℝ := 2 * π ^ ((d : ℝ) / 2) / (Real.Gamma (s / 2) * (d - s)) with hκ
  have hM : ∀ Λ : Submodule ℤ (Euc d), meanConst Λ s = κ * (ZLattice.covolume Λ)⁻¹ := fun Λ ↦ by
    rw [meanConst, hκ]
    ring
  have hMt := (h1.inv₀ hV.ne').const_mul κ
  have hMt' := (h1'.inv₀ hV.ne').const_mul κ
  have hLt := (h1.rpow_const (p := -(s / d)) (.inl hV.ne')).const_mul C
  have hLt' := (h1'.rpow_const (p := -(s / d)) (.inl hV.ne')).const_mul C'
  set g := (Real.Gamma (s / 2 + 1))⁻¹
  have hkt : Tendsto (fun q ↦ K * (l q ^ 2 - 1)) atTop (𝓝 0) := by
    simpa using (hl2t.sub_const 1).const_mul K
  have h3 := le_of_tendsto_of_tendsto ((hLt'.add hMt').add_const g)
    ((((hμt.add (hkt.mul_const (2 ^ s))).mul hLt).add (hμt.mul (hMt.add_const g))).add
      (hkt.mul ((hMt.const_mul (2 ^ d)).add_const g)) ) (by
    filter_upwards [hl2t.eventually_lt_const (by norm_num : (1 : ℝ) < 2)] with q hq
    have h4 := hK (b q) (b' q) (A q) (l q) (μ q) _ _ (hl q) hq.le (le_max_left _ _)
      (le_max_right _ _) (hA q) (hA1 q) (hAl q) ((hasSecondOrderTerm_iff hs hsd _ _).1 (hC q))
      ((hasSecondOrderTerm_iff hs hsd _ _).1 (hC' q))
    rwa [hM, hM] at h4)
  have h5 : 0 < V ^ (-(s / d)) := Real.rpow_pos_of_pos hV _
  refine le_of_mul_le_mul_right ?_ h5
  linear_combination h3

end Dilation

end PeriodicRiesz
