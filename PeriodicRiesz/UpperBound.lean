/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Energy.Asymptotic
public import PeriodicRiesz.Potential.Epstein
public import PeriodicRiesz.Special.BallEnergy

/-!
# The upper bound for the minimal energy

Section 2.1 and Remark 2 of J. Marzo, J. Ortega-Cerdà, *Expected Riesz energy of some
determinantal processes on flat tori*, Constr. Approx. 47 (2018), 75–88. The constant `C_{s,d}` is
the one of the asymptotic formula (2) of Hardin, Saff, Simanek and Su. In this file
`HasSecondOrderTerm Λ s C` is the hypothesis that (2) holds with the constant `C`; it is proved in
`PeriodicRiesz.Energy.SecondOrder`.

The minimal energy of `t` points is bounded by the expected energy of the determinantal process with
`t` frequencies (`minEnergy_le_integral_energy`). For the frequencies of the ball `D^*`,
Proposition 2 and Proposition 3 give `C_{s,d} ≤ A_{s,d}` (`HasSecondOrderTerm.le_constA`), and the
rearrangement inequality gives the bound for every bounded set (`HasSecondOrderTerm.le_contEnergy`).
The bound `minEnergy_le_constA` does not use (2): it follows from the monotonicity of
`ℰ(n) / (n (n - 1))`. The bound `C_{s,d} ≤ ζ_Λ(s)` (`HasSecondOrderTerm.le_epsteinZeta`) comes from
the energy of the points of `m⁻¹ Λ`.

## Implementation notes

* `HasSecondOrderTerm.le_contEnergy` is for every bounded measurable `D`, although Proposition 2
  needs a boundary of measure zero, and the comparison with (2) is along the numbers `t_N` of points
  of the process; see item 1.13 of `NOTEBOOK.md`.
* `minEnergy_le_constA` is the bound of Section 2.1 without (2), see item 3.1 of `NOTEBOOK.md`.
-/

public section

open MeasureTheory Metric Set Filter Module Topology Pointwise Asymptotics
open scoped ENNReal Real

namespace PeriodicRiesz

variable {d : ℕ} {s : ℝ}

/-- The energies of the configurations of `n` points are bounded below. -/
theorem bddBelow_energy (Λ : Submodule ℤ (Euc d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hs : 0 < s) (n : ℕ) :
    BddBelow (range fun ω : {ω : Fin n → Euc d // ∀ i j, i ≠ j → ω i - ω j ∉ Λ} ↦
      energy Λ s ω.val) := by
  obtain ⟨C, hC⟩ := exists_le_periodicRiesz_re (Λ := Λ) hs
  refine ⟨∑ k : Fin n, ∑ j with j ≠ k, C, ?_⟩
  rintro _ ⟨ω, rfl⟩
  exact Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ hC _

/-! ### Auxiliary results -/

/-- There are configurations of `n` points that are different modulo `Λ`. -/
theorem nonempty_admissible (Λ : Submodule ℤ (Euc d)) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (hd : 0 < d) (n : ℕ) :
    Nonempty {ω : Fin n → Euc d // ∀ i j, i ≠ j → ω i - ω j ∉ Λ} := by
  have : Module.Free ℤ Λ := ZLattice.module_free ℝ Λ
  have : Module.Finite ℤ Λ := ZLattice.module_finite ℝ Λ
  set b := Module.Free.chooseBasis ℤ Λ
  set e := b.ofZLatticeBasis ℝ Λ with he
  have : Nonempty (Module.Free.ChooseBasisIndex ℤ Λ) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    exact e.index_nonempty
  obtain ⟨i₀⟩ := this
  refine ⟨⟨fun k ↦ ((k : ℕ) / n : ℝ) • e i₀, fun i j hij hmem ↦ hij ?_⟩⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  rw [← sub_smul] at hmem
  have h := b.ofZLatticeBasis_repr_apply ℝ Λ ⟨_, hmem⟩ i₀
  rw [← he] at h
  simp only [map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one] at h
  set z : ℤ := b.repr ⟨_, hmem⟩ i₀
  have h1 : ((i : ℕ) : ℝ) - (j : ℕ) = z * n := by
    rw [← h]
    field_simp
  have h2 : ((i : ℕ) : ℤ) - (j : ℕ) = z * n := by exact_mod_cast h1
  have h3 : ((i : ℕ) : ℤ) - (j : ℕ) = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd (m := n) ⟨z, by rw [h2, mul_comm]⟩ ?_
    have := i.isLt
    have := j.isLt
    rw [abs_lt]
    omega
  exact Fin.ext (by omega)

/-- In the energies of the configurations obtained by removing one point, each pair of points is
counted `n - 1` times. -/
private theorem sum_energy_succAbove {n : ℕ} (Λ : Submodule ℤ (Euc d)) (ω : Fin (n + 1) → Euc d) :
    ∑ i : Fin (n + 1), energy Λ s (ω ∘ i.succAbove) = ((n : ℝ) - 1) * energy Λ s ω := by
  set f : Fin (n + 1) → Fin (n + 1) → ℝ := fun k j ↦
    if j ≠ k then (periodicRiesz Λ s (ω k - ω j)).re else 0 with hf
  have hE : energy Λ s ω = ∑ k, ∑ j, f k j := by
    simp only [energy, Finset.sum_filter, hf]
  have hi : ∀ i : Fin (n + 1), energy Λ s (ω ∘ i.succAbove) =
      (∑ k, ∑ j, f k j) - (∑ j, f i j) - ∑ k, f k i := by
    intro i
    have h1 : energy Λ s (ω ∘ i.succAbove) = ∑ k, ∑ j, f (i.succAbove k) (i.succAbove j) := by
      simp only [energy, Finset.sum_filter, hf, Function.comp_apply, ne_eq,
        Fin.succAbove_right_inj]
    have h2 : ∀ g : Fin (n + 1) → ℝ, ∑ k, g (i.succAbove k) = (∑ k, g k) - g i := fun g ↦ by
      rw [Fin.sum_univ_succAbove g i, add_sub_cancel_left]
    have h3 : f i i = 0 := by simp [hf]
    rw [h1]
    simp_rw [h2 (f _)]
    rw [h2 fun k ↦ (∑ j, f k j) - f k i, Finset.sum_sub_distrib, h3]
    ring
  simp_rw [hi]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Finset.sum_comm (f := fun i k ↦ f k i), ← hE, nsmul_eq_mul]
  push_cast
  ring

/-- `ℰ_{s,Λ}(t) ≤ 𝔼 E_{s,Λ}(ω)`, for the process with the `t` frequencies `κ`. -/
theorem minEnergy_le_integral_energy (b : Basis (Fin d) ℝ (Euc d)) (hs : 0 < s) (hsd : s < d)
    {κ : Finset (Euc d)} (hκ : (κ : Set (Euc d)) ⊆ dualLattice (latticeOf b)) :
    minEnergy (latticeOf b) s κ.card ≤
      ∫ ω, energy (latticeOf b) s ω ∂dppMeasure (torusMeasure b) (latticeKernel κ) κ.card := by
  obtain ⟨hK, ht⟩ := isProjectionKernel_latticeKernel b hκ
  have := isProbabilityMeasure_dppMeasure hK ht
  have hΩ : ∀ᵐ x ∂torusMeasure b, x ∈ ZSpan.fundamentalDomain b :=
    Measure.ae_smul_measure (ae_restrict_mem (ZSpan.fundamentalDomain_measurableSet b)) _
  have hpi : ∀ᵐ ω ∂Measure.pi (fun _ : Fin κ.card ↦ torusMeasure b),
      ∀ i, ω i ∈ ZSpan.fundamentalDomain b :=
    ae_all_iff.2 fun i ↦ (Measure.tendsto_eval_ae_ae (i := i)).eventually hΩ
  have hP : ∀ᵐ ω ∂dppMeasure (torusMeasure b) (latticeKernel κ) κ.card,
      ∀ i, ω i ∈ ZSpan.fundamentalDomain b :=
    (withDensity_absolutelyContinuous _ _).ae_le hpi
  have hle : ∀ᵐ ω ∂dppMeasure (torusMeasure b) (latticeKernel κ) κ.card,
      minEnergy (latticeOf b) s κ.card ≤ energy (latticeOf b) s ω := by
    filter_upwards [hP, ae_injective_dppMeasure hK ht] with ω hω hinj
    have hadm : ∀ i j, i ≠ j → ω i - ω j ∉ latticeOf b := by
      intro i j hij hmem
      refine hij (hinj ?_)
      have h := ZSpan.fract_zSpan_add b (ω j) hmem
      rwa [sub_add_cancel, ZSpan.fract_eq_self.2 (hω i), ZSpan.fract_eq_self.2 (hω j)] at h
    exact ciInf_le (bddBelow_energy (latticeOf b) hs κ.card) ⟨ω, hadm⟩
  have h := integral_mono_ae (integrable_const _)
    (integrable_energy_dppMeasure b hs hsd hκ) hle
  simpa using h

/-- `ℰ_{s,Λ}(n) / (n (n - 1))` does not decrease with `n`. -/
theorem minEnergy_div_mono (Λ : Submodule ℤ (Euc d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hd : 0 < d) (hs : 0 < s) {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    minEnergy Λ s m / (m * (m - 1)) ≤ minEnergy Λ s n / (n * (n - 1)) := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih =>
    refine ih.trans ?_
    have hn : 2 ≤ n := hm.trans hmn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : Nonempty {ω : Fin (n + 1) → Euc d // ∀ i j, i ≠ j → ω i - ω j ∉ Λ} :=
      nonempty_admissible Λ hd (n + 1)
    have h1 : (0 : ℝ) < n - 1 := by linarith
    have key : ((n : ℝ) + 1) * minEnergy Λ s n / (n - 1) ≤ minEnergy Λ s (n + 1) := by
      refine le_ciInf fun ω ↦ ?_
      rw [div_le_iff₀ h1, mul_comm (energy Λ s ω.val), ← sum_energy_succAbove]
      have h2 : ∀ i : Fin (n + 1), minEnergy Λ s n ≤ energy Λ s (ω.val ∘ i.succAbove) :=
        fun i ↦ ciInf_le (bddBelow_energy Λ hs n)
          ⟨ω.val ∘ i.succAbove, fun j k hjk ↦
            ω.property _ _ fun h ↦ hjk (Fin.succAbove_right_injective h)⟩
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h2 i
    rw [div_le_iff₀ h1] at key
    have hn0 : (0 : ℝ) < n := by linarith
    push_cast
    rw [add_sub_cancel_right, div_le_div_iff₀ (mul_pos hn0 h1) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left key hn0.le]

/-! ### Section 2.1 -/

/-- `A_{s,d} < 0` for `0 < s < d`. -/
theorem constA_neg (hs : 0 < s) (hsd : s < d) : constA d s < 0 := by
  have hd : 0 < d := by exact_mod_cast hs.trans hsd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have := Real.pi_pos
  have hω : 0 < sphereArea d := sphereArea_pos hd
  have := Real.Gamma_pos_of_pos (half_pos (sub_pos.2 hsd))
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < d + 1 by positivity)
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < (s + 1) / 2 by positivity)
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < (d : ℝ) / 2 + 1 by positivity)
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < s / 2 + 1 by positivity)
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < (d + s) / 2 + 1 by positivity)
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < ((d : ℝ) + 1) / 2 by positivity)
  have := Real.rpow_pos_of_pos (div_pos hd' hω) (1 / (d : ℝ))
  unfold constA
  rw [neg_lt_zero]
  positivity

/-- The ball `D^*` of Proposition 3 satisfies `|Λ| |D^*| = 1`, and its boundary has measure
zero. -/
private theorem covolume_mul_volume_ball (Λ : Submodule ℤ (Euc d)) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (hs : 0 < s) (hsd : s < d) {r : ℝ}
    (hr : r = (d * (ZLattice.covolume Λ)⁻¹ / sphereArea d) ^ (1 / (d : ℝ))) :
    ZLattice.covolume Λ * volume.real (ball (0 : Euc d) r) = 1 ∧
      volume (frontier (ball (0 : Euc d) r)) = 0 := by
  have hd : 0 < d := by exact_mod_cast hs.trans hsd
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hr0 : 0 < r := by
    have := sphereArea_pos hd
    have := ZLattice.covolume_pos Λ
    have : (0 : ℝ) < d := by exact_mod_cast hd
    rw [hr]
    positivity
  refine ⟨(mul_comm _ _).trans (proposition3 Λ hs hsd hr).1, ?_⟩
  rw [frontier_ball _ hr0.ne']
  exact Measure.addHaar_sphere _ _ _

/-- The energy term of Proposition 2 for the ball `D^*`. -/
private theorem contEnergy_ball_eq (Λ : Submodule ℤ (Euc d)) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (hs : 0 < s) (hsd : s < d) {r : ℝ}
    (hr : r = (d * (ZLattice.covolume Λ)⁻¹ / sphereArea d) ^ (1 / (d : ℝ))) :
    π ^ (s - (d : ℝ) / 2) * Real.Gamma ((d - s) / 2) /
          (Real.Gamma (s / 2) * ZLattice.covolume Λ) *
        contEnergy (dualMeasure Λ) (ball 0 r) (d - s) =
      -(constA d s * ZLattice.covolume Λ ^ (-(s / d))) := by
  have hcov := ZLattice.covolume_pos Λ
  have h2 := (proposition3 Λ hs hsd hr).2
  rw [integral_realBesselJ_sq hs hsd] at h2
  have h3 : constA d s = -(π ^ (s - (d : ℝ) / 2) * Real.Gamma ((d - s) / 2) /
      (Real.Gamma (s / 2) * ZLattice.covolume Λ ^ (1 - s / d)) *
      contEnergy (dualMeasure Λ) (ball 0 r) (d - s)) := by
    rw [constA, h2]
  have h4 : ZLattice.covolume Λ ^ (1 - s / d) =
      ZLattice.covolume Λ * ZLattice.covolume Λ ^ (-(s / d)) := by
    rw [sub_eq_add_neg, Real.rpow_add hcov, Real.rpow_one]
  have h5 : ZLattice.covolume Λ ^ (-(s / d)) ≠ 0 := (Real.rpow_pos_of_pos hcov _).ne'
  rw [h3, h4]
  field_simp

/-- The bound of Section 2.1 for an open set with a boundary of measure zero, as in the paper: the
asymptotic formula (2) along the numbers of frequencies, and Proposition 2. -/
private theorem secondOrderTerm_le_of_isOpen (b : Basis (Fin d) ℝ (Euc d)) (hs : 0 < s)
    (hsd : s < d) {C : ℝ} (hC : HasSecondOrderTerm (latticeOf b) s C) {D : Set (Euc d)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hf : volume (frontier D) = 0)
    (hv : ZLattice.covolume (latticeOf b) * volume.real D = 1) :
    C * ZLattice.covolume (latticeOf b) ^ (-(s / d)) ≤
      -(π ^ (s - (d : ℝ) / 2) * Real.Gamma ((d - s) / 2) /
          (Real.Gamma (s / 2) * ZLattice.covolume (latticeOf b)) *
        contEnergy (dualMeasure (latticeOf b)) D (d - s)) := by
  have hd : 0 < d := by exact_mod_cast hs.trans hsd
  obtain ⟨κ, hκ⟩ := exists_frequencies b hDb
  set t : ℕ → ℕ := fun N ↦ (κ N).card
  set c : ℝ := meanConst (latticeOf b) s
  set q : ℝ := 1 + s / d
  set A : ℝ := C * ZLattice.covolume (latticeOf b) ^ (-(s / d))
  set B : ℝ := π ^ (s - (d : ℝ) / 2) * Real.Gamma ((d - s) / 2) /
    (Real.Gamma (s / 2) * ZLattice.covolume (latticeOf b)) *
    contEnergy (dualMeasure (latticeOf b)) D (d - s)
  have htN : Tendsto (fun N ↦ (t N : ℝ) / N) atTop (𝓝 1) :=
    tendsto_card_frequencies b hd hD hDb hf hv hκ
  have htop : Tendsto t atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    refine (htN.pos_mul_atTop one_pos tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [div_mul_cancel₀ _ this]
  have h1 : Tendsto (fun N ↦ (minEnergy (latticeOf b) s (t N) -
      (c * (t N : ℝ) ^ 2 + A * (t N : ℝ) ^ q)) / (t N : ℝ) ^ q) atTop (𝓝 0) :=
    (hC.comp_tendsto htop).tendsto_div_nhds_zero
  have h2 : Tendsto (fun N ↦ (∫ ω, energy (latticeOf b) s ω
        ∂dppMeasure (torusMeasure b) (latticeKernel (κ N)) (κ N).card -
      (c * (t N : ℝ) ^ 2 - B * (t N : ℝ) ^ q)) / (t N : ℝ) ^ q) atTop (𝓝 0) :=
    (proposition2 b hs hsd hD hDb hf hv hκ).tendsto_div_nhds_zero
  have h3 := h2.sub h1
  rw [sub_zero] at h3
  have h4 : A + B ≤ 0 := by
    refine ge_of_tendsto h3 ?_
    filter_upwards [htop.eventually_gt_atTop 0] with N hN
    have h5 : minEnergy (latticeOf b) s (t N) ≤ ∫ ω, energy (latticeOf b) s ω
        ∂dppMeasure (torusMeasure b) (latticeKernel (κ N)) (κ N).card :=
      minEnergy_le_integral_energy b hs hsd (fun w hw ↦ ((hκ N w).1 hw).1)
    have h6 : (0 : ℝ) < (t N : ℝ) ^ q := Real.rpow_pos_of_pos (by exact_mod_cast hN) _
    rw [← sub_div, le_div_iff₀ h6]
    linear_combination h5
  linarith

/-- Section 2.1 with the ball: `C_{s,d} ≤ A_{s,d}`. -/
theorem HasSecondOrderTerm.le_constA (b : Basis (Fin d) ℝ (Euc d)) (hs : 0 < s) (hsd : s < d)
    {C : ℝ} (hC : HasSecondOrderTerm (latticeOf b) s C) : C ≤ constA d s := by
  set r : ℝ := (d * (ZLattice.covolume (latticeOf b))⁻¹ / sphereArea d) ^ (1 / (d : ℝ)) with hr
  obtain ⟨hv, hf⟩ := covolume_mul_volume_ball (latticeOf b) hs hsd hr
  have h := secondOrderTerm_le_of_isOpen b hs hsd hC isOpen_ball isBounded_ball hf hv
  rw [contEnergy_ball_eq (latticeOf b) hs hsd hr, neg_neg] at h
  exact le_of_mul_le_mul_right h (Real.rpow_pos_of_pos (ZLattice.covolume_pos (latticeOf b)) _)

/-- Representatives of `m⁻¹ Λ / Λ` indexed by the group `(ℤ/m)^d`: the map `p` is a group
morphism modulo `Λ`, and it induces a bijection from `(ℤ/m)^d` onto `m⁻¹ Λ / Λ`. -/
private theorem exists_divisionPoints (b : Basis (Fin d) ℝ (Euc d)) {m : ℕ} (hm : 0 < m) :
    ∃ p : (Fin d → ZMod m) → Euc d, p 0 = 0 ∧
      (∀ g h, p g - p h - p (g - h) ∈ latticeOf b) ∧
      (∀ g h, p g - p h ∈ latticeOf b → g = h) ∧
      (∀ u, (m : ℝ) • p u ∈ latticeOf b) ∧
      ∀ y, (m : ℝ) • y ∈ latticeOf b → ∃ u, y - p u ∈ latticeOf b := by
  have : NeZero m := ⟨hm.ne'⟩
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  set p : (Fin d → ZMod m) → Euc d := fun g ↦ ∑ i, (((g i).val : ℝ) / m) • b i with hp
  have hmem : ∀ x : Euc d, x ∈ latticeOf b ↔ ∀ i, ∃ z : ℤ, b.repr x i = z := by
    intro x
    rw [b.mem_span_iff_repr_mem ℤ]
    simp only [Set.mem_range, eq_intCast, eq_comm]
  have hrepr : ∀ g i, b.repr (p g) i = ((g i).val : ℝ) / m := by
    intro g i
    rw [hp]
    exact congrFun (b.repr_sum_self _) i
  -- an integer divisible by `m` gives an integer quotient
  have hdiv : ∀ z : ℤ, (z : ZMod m) = 0 → ∃ k : ℤ, (z : ℝ) / m = k := by
    intro z hz
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z m).1 hz
    refine ⟨k, ?_⟩
    rw [hk]
    push_cast
    field_simp
  have hinj : ∀ g h, p g - p h ∈ latticeOf b → g = h := by
    intro g h hgh
    funext i
    obtain ⟨z, hz⟩ := (hmem _).1 hgh i
    rw [map_sub, Finsupp.sub_apply, hrepr, hrepr, ← sub_div, div_eq_iff hm0] at hz
    have h1 : ((g i).val : ℤ) - (h i).val = z * m := by exact_mod_cast hz
    have h2 := congrArg (fun n : ℤ ↦ (n : ZMod m)) h1
    simpa [sub_eq_zero] using h2
  have hsub : ∀ g h, p g - p h - p (g - h) ∈ latticeOf b := by
    intro g h
    refine (hmem _).2 fun i ↦ ?_
    obtain ⟨k, hk⟩ := hdiv (((g i).val : ℤ) - (h i).val - ((g - h) i).val) (by simp)
    refine ⟨k, ?_⟩
    rw [← hk, map_sub, map_sub, Finsupp.sub_apply, Finsupp.sub_apply, hrepr, hrepr, hrepr]
    push_cast
    ring
  refine ⟨p, by simp [hp], hsub, hinj, fun u ↦ ?_, fun y hy ↦ ?_⟩
  · refine (hmem _).2 fun i ↦ ⟨(u i).val, ?_⟩
    rw [map_smul, Finsupp.smul_apply, hrepr, smul_eq_mul, mul_div_cancel₀ _ hm0]
    rfl
  · choose z hz using (hmem _).1 hy
    set u : Fin d → ZMod m := fun i ↦ (z i : ZMod m) with hu
    refine ⟨u, (hmem _).2 fun i ↦ ?_⟩
    obtain ⟨k, hk⟩ := hdiv (z i - (u i).val) (by simp [hu])
    refine ⟨k, ?_⟩
    have h1 := hz i
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
    rw [← hk, map_sub, Finsupp.sub_apply, hrepr]
    push_cast
    rw [← h1]
    field_simp

/-- For `s < d` and a set `R` of representatives of the nonzero classes of `m⁻¹ Λ / Λ`,
`∑_{x ∈ R} F_{s,Λ}(x) = (m^s - 1) ζ_Λ(s) + #R · meanConst`, with real values. -/
private theorem re_sum_periodicRiesz_division_points (Λ : Submodule ℤ (Euc d))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] {m : ℕ} (hm : 0 < m) {R : Finset (Euc d)}
    (hR : ∀ x ∈ R, (m : ℝ) • x ∈ Λ ∧ x ∉ Λ)
    (hR' : ∀ y, (m : ℝ) • y ∈ Λ → y ∉ Λ → ∃! x, x ∈ R ∧ y - x ∈ Λ) (hsd : s < d) :
    ∑ x ∈ R, (periodicRiesz Λ s x).re =
      ((m : ℝ) ^ s - 1) * (epsteinZeta Λ s).re + R.card * meanConst Λ s := by
  have hsum := sum_periodicRiesz_division_points Λ hm hR hR' (s := (s : ℂ))
    (by exact_mod_cast hsd.ne)
  have hZ : epsteinZeta Λ s = ((epsteinZeta Λ s).re : ℂ) :=
    Complex.ext rfl (by simp [epsteinZeta_im])
  have h1 : (m : ℂ) ^ (s : ℂ) = (((m : ℝ) ^ s : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have h2 : (π : ℂ) ^ ((d : ℂ) / 2) = ((π ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow Real.pi_pos.le]
    push_cast
    rfl
  have h3 : Complex.Gamma ((s : ℂ) / 2) = (Real.Gamma (s / 2) : ℂ) := by
    rw [← Complex.Gamma_ofReal]
    push_cast
    rfl
  have h4 : 2 * (π : ℂ) ^ ((d : ℂ) / 2) * ((ZLattice.covolume Λ : ℝ) : ℂ)⁻¹ /
      (Complex.Gamma ((s : ℂ) / 2) * (d - s)) = (meanConst Λ s : ℂ) := by
    rw [h2, h3, meanConst]
    push_cast
    ring
  rw [h1, hZ, h4] at hsum
  have h5 := congrArg Complex.re hsum
  rw [Complex.re_sum] at h5
  rw [h5]
  norm_cast

/-- The energy of the `m^d` points of `m⁻¹ Λ` modulo `Λ`. -/
theorem exists_energy_division_points (b : Basis (Fin d) ℝ (Euc d)) {m : ℕ}
    (hm : 0 < m) (hsd : s < d) :
    ∃ ω : Fin (m ^ d) → Euc d, (∀ i j, i ≠ j → ω i - ω j ∉ latticeOf b) ∧
      (∀ i, (m : ℝ) • ω i ∈ latticeOf b) ∧
      (∀ y, (m : ℝ) • y ∈ latticeOf b → ∃ i, y - ω i ∈ latticeOf b) ∧
      energy (latticeOf b) s ω = ((m ^ d : ℕ) : ℝ) *
        (((m : ℝ) ^ s - 1) * (epsteinZeta (latticeOf b) s).re +
          (((m ^ d : ℕ) : ℝ) - 1) * meanConst (latticeOf b) s) := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨p, hp0, hsub, hinj, hsmul, hsurj⟩ := exists_divisionPoints b hm
  have hpinj : Function.Injective p := fun g h hgh ↦
    hinj g h (by rw [hgh, sub_self]; exact zero_mem _)
  have hnot : ∀ u, u ≠ 0 → p u ∉ latticeOf b := fun u hu h ↦
    hu (hinj u 0 (by rwa [hp0, sub_zero]))
  set R : Finset (Euc d) := (Finset.univ.erase 0).image p with hRdef
  have hR : ∀ x ∈ R, (m : ℝ) • x ∈ latticeOf b ∧ x ∉ latticeOf b := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨hsmul u, hnot u (Finset.ne_of_mem_erase hu)⟩
  have hR' : ∀ y, (m : ℝ) • y ∈ latticeOf b → y ∉ latticeOf b →
      ∃! x, x ∈ R ∧ y - x ∈ latticeOf b := by
    intro y hy hy'
    obtain ⟨u, hyu⟩ := hsurj y hy
    have hu0 : u ≠ 0 := by
      intro h
      rw [h, hp0, sub_zero] at hyu
      exact hy' hyu
    refine ⟨p u, ⟨Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hu0, Finset.mem_univ _⟩), hyu⟩, ?_⟩
    rintro x ⟨hx, hyx⟩
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
    refine congrArg p (hinj v u ?_)
    have := sub_mem hyu hyx
    rwa [sub_sub_sub_cancel_left] at this
  have hcard : Fintype.card (Fin d → ZMod m) = m ^ d := by simp
  set e : Fin (m ^ d) ≃ (Fin d → ZMod m) := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨p ∘ e, fun i j hij h ↦ hij (e.injective (hinj _ _ h)), fun i ↦ hsmul _, fun y hy ↦ ?_, ?_⟩
  · obtain ⟨u, hu⟩ := hsurj y hy
    exact ⟨e.symm u, by simpa using hu⟩
  -- the energy
  set F : Euc d → ℝ := fun x ↦ (periodicRiesz (latticeOf b) s x).re with hF
  have hper : ∀ g h, F (p g - p h) = F (p (g - h)) := by
    intro g h
    have := periodicRiesz_add_mem (Λ := latticeOf b) (s : ℂ) (p (g - h)) (hsub g h)
    rw [add_sub_cancel] at this
    simp only [hF, this]
  have hE : energy (latticeOf b) s (p ∘ e) = ((m ^ d : ℕ) : ℝ) * ∑ x ∈ R, F x := by
    set f : (Fin d → ZMod m) → ℝ := fun u ↦ if u ≠ 0 then F (p u) else 0 with hf
    have h1 : energy (latticeOf b) s (p ∘ e) = ∑ g, ∑ h, f (g - h) := by
      rw [energy, ← e.sum_comp]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_filter, ← e.sum_comp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [hf, sub_ne_zero, e.injective.ne_iff, ne_comm (a := j), Function.comp_apply]
      exact if_congr Iff.rfl (hper _ _) rfl
    have h2 : ∀ g, ∑ h, f (g - h) = ∑ u, f u := fun g ↦ (Equiv.subLeft g).sum_comp f
    have h3 : ∑ u, f u = ∑ x ∈ R, F x := by
      rw [hRdef, Finset.sum_image hpinj.injOn, ← Finset.filter_ne' Finset.univ, Finset.sum_filter]
    simp_rw [h1, h2]
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, h3]
  have hRcard : (R.card : ℝ) = ((m ^ d : ℕ) : ℝ) - 1 := by
    rw [hRdef, Finset.card_image_of_injective _ hpinj, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, hcard, Nat.cast_sub (Nat.one_le_pow _ _ hm), Nat.cast_one]
  rw [hE, re_sum_periodicRiesz_division_points (latticeOf b) hm hR hR' hsd, hRcard]

/-- Section 2.1: `C_{s,d} ≤ -π^{s-d/2} Γ((d-s)/2) / (Γ(s/2) |Λ|^{1-s/d}) I_ν^D(d - s)` for every
bounded measurable `D` with `|D| |Λ| = 1`. -/
theorem HasSecondOrderTerm.le_contEnergy (b : Basis (Fin d) ℝ (Euc d)) (hs : 0 < s) (hsd : s < d)
    {C : ℝ} (hC : HasSecondOrderTerm (latticeOf b) s C) {D : Set (Euc d)} (hD : MeasurableSet D)
    (hDb : Bornology.IsBounded D)
    (hv : ZLattice.covolume (latticeOf b) * volume.real D = 1) :
    C ≤ -(π ^ (s - (d : ℝ) / 2) * Real.Gamma ((d - s) / 2) /
        (Real.Gamma (s / 2) * ZLattice.covolume (latticeOf b) ^ (1 - s / d)) *
        contEnergy (dualMeasure (latticeOf b)) D (d - s)) := by
  have hcov := ZLattice.covolume_pos (latticeOf b)
  have hds : (0 : ℝ) < d - s := by linarith
  obtain ⟨h1, h2⟩ := proposition3 (latticeOf b) hs hsd rfl
  rw [integral_realBesselJ_sq hs hsd] at h2
  have hvol : volume (ball (0 : Euc d)
      ((d * (ZLattice.covolume (latticeOf b))⁻¹ / sphereArea d) ^ (1 / (d : ℝ)))) = volume D := by
    rw [← ENNReal.toReal_eq_toReal_iff' measure_ball_lt_top.ne hDb.measure_lt_top.ne]
    exact mul_right_cancel₀ hcov.ne' (h1.trans (hv.symm.trans (mul_comm _ _)))
  have h3 := contEnergy_le_ball hD hvol hds (by linarith) (latticeOf b)
  have h4 : C ≤ constA d s := HasSecondOrderTerm.le_constA b hs hsd hC
  have hk : 0 ≤ π ^ (s - (d : ℝ) / 2) * Real.Gamma ((d - s) / 2) /
      (Real.Gamma (s / 2) * ZLattice.covolume (latticeOf b) ^ (1 - s / d)) := by
    rw [← div_div]
    exact div_nonneg (fourierConst_pos hs hsd).le (Real.rpow_nonneg hcov.le _)
  rw [constA, ← h2] at h4
  have := mul_le_mul_of_nonneg_left h3 hk
  linarith

/-- The bound of Section 2.1 along the numbers `t_N` of frequencies of the ball `D^*`, by
Proposition 2. -/
private theorem eventually_minEnergy_card_le (b : Basis (Fin d) ℝ (Euc d)) (hs : 0 < s)
    (hsd : s < d) {r : ℝ}
    (hr : r = (d * (ZLattice.covolume (latticeOf b))⁻¹ / sphereArea d) ^ (1 / (d : ℝ)))
    {κ : ℕ → Finset (Euc d)} (hκ : ∀ N w, w ∈ κ N ↔
      w ∈ dualLattice (latticeOf b) ∧ w ∈ (N : ℝ) ^ (1 / (d : ℝ)) • ball (0 : Euc d) r)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N in atTop, minEnergy (latticeOf b) s (κ N).card ≤
      meanConst (latticeOf b) s * ((κ N).card : ℝ) ^ 2 +
        (constA d s * ZLattice.covolume (latticeOf b) ^ (-(s / d)) + η) *
          ((κ N).card : ℝ) ^ (1 + s / d) := by
  obtain ⟨hv, hf⟩ := covolume_mul_volume_ball (latticeOf b) hs hsd hr
  have h2 := (proposition2 b hs hsd isOpen_ball isBounded_ball hf hv hκ).def hη
  filter_upwards [h2] with N hN
  have h1 := minEnergy_le_integral_energy b hs hsd (κ := κ N) (fun w hw ↦ ((hκ N w).1 hw).1)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    contEnergy_ball_eq (latticeOf b) hs hsd hr] at hN
  have h3 := (le_abs_self _).trans hN
  unfold meanConst
  linear_combination h1 + h3

/-- There is a `δ > 0` with `x (1 + δ)^p < y` if `x < y`. -/
private theorem exists_pos_mul_rpow_lt {x y : ℝ} (h : x < y) (p : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ x * (1 + δ) ^ p < y := by
  have h1 : Tendsto (fun δ : ℝ ↦ x * (1 + δ) ^ p) (𝓝 0) (𝓝 (x * (1 + 0) ^ p)) :=
    ((tendsto_const_nhds.add tendsto_id).rpow_const (Or.inl (by norm_num))).const_mul _
  rw [add_zero, Real.one_rpow, mul_one] at h1
  have h2 := (h1.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).eventually_lt_const h
  obtain ⟨δ, h3, h4⟩ := (h2.and self_mem_nhdsWithin).exists
  exact ⟨δ, h4, h3⟩

/-- If `t_N / N → 1` and `L > 0`, then `t_{⌈L n⌉} / n → L`. -/
private theorem tendsto_comp_ceil_div {t : ℕ → ℕ}
    (ht : Tendsto (fun N ↦ (t N : ℝ) / N) atTop (𝓝 1)) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun n : ℕ ↦ (t ⌈L * n⌉₊ : ℝ) / n) atTop (𝓝 L) := by
  have hNn : Tendsto (fun n : ℕ ↦ (⌈L * n⌉₊ : ℝ) / n) atTop (𝓝 L) :=
    (tendsto_nat_ceil_mul_div_atTop (R := ℝ) hL.le).comp tendsto_natCast_atTop_atTop
  have hN : Tendsto (fun n : ℕ ↦ ⌈L * n⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hL)
  have h := (ht.comp hN).mul hNn
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [hN.eventually_gt_atTop 0] with n hn
  have : (⌈L * n⌉₊ : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  exact div_mul_div_cancel₀ this

/-- If `T_n / n → L > 0`, then `(T_n / n)^p (1 - 1/n) / (1 - 1/T_n) → L^p`. -/
theorem tendsto_ratio_rpow_mul {T : ℕ → ℕ} {L : ℝ} (hL : 0 < L)
    (hT : Tendsto (fun n ↦ (T n : ℝ) / n) atTop (𝓝 L)) (p : ℝ) :
    Tendsto (fun n : ℕ ↦ ((T n : ℝ) / n) ^ p * ((1 - (n : ℝ)⁻¹) / (1 - (T n : ℝ)⁻¹))) atTop
      (𝓝 (L ^ p)) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have h2 : Tendsto (fun n ↦ (T n : ℝ)⁻¹) atTop (𝓝 0) := by
    have h := (hT.inv₀ hL.ne').mul h1
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have h3 := (h1.const_sub 1).div (h2.const_sub 1) (by norm_num)
  rw [sub_zero, div_one] at h3
  have h4 := (hT.rpow_const (p := p) (Or.inl hL.ne')).mul h3
  rwa [mul_one] at h4

/-- The bound for `n` points that follows from a bound for `T ≥ n` points and the monotonicity of
`ℰ(n) / (n (n - 1))`. -/
theorem le_of_div_mul_sub_one_le {n T : ℕ} (hn : 2 ≤ n) (hnT : n ≤ T) {c K q x y : ℝ}
    (hc : 0 ≤ c) (hmono : x / (n * (n - 1)) ≤ y / (T * (T - 1)))
    (hy : y ≤ c * (T : ℝ) ^ 2 + K * (T : ℝ) ^ q) :
    x ≤ c * (n : ℝ) ^ 2 +
      K * ((n : ℝ) ^ q * (((T : ℝ) / n) ^ (q - 2) * ((1 - (n : ℝ)⁻¹) / (1 - (T : ℝ)⁻¹)))) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnT' : (n : ℝ) ≤ T := by exact_mod_cast hnT
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hT1 : (0 : ℝ) < T - 1 := by linarith
  rw [div_le_iff₀ (mul_pos hn0 hn1)] at hmono
  set ρ : ℝ := n * (n - 1) / (T * (T - 1)) with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg (mul_nonneg hn0.le hn1.le) (mul_nonneg hT0.le hT1.le)
  have h5 : x ≤ ρ * (c * (T : ℝ) ^ 2 + K * (T : ℝ) ^ q) :=
    calc x ≤ y / (T * (T - 1)) * (n * (n - 1)) := hmono
      _ = ρ * y := by
        rw [hρ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hy hρ0
  have h6 : ρ * (c * (T : ℝ) ^ 2) ≤ c * (n : ℝ) ^ 2 := by
    have h : ρ * (T : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
      have e : ρ * (T : ℝ) ^ 2 = n * ((n - 1) * T) / (T - 1) := by
        rw [hρ]
        field_simp
      rw [e, div_le_iff₀ hT1, sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hn0.le
    calc ρ * (c * (T : ℝ) ^ 2) = c * (ρ * (T : ℝ) ^ 2) := by ring
      _ ≤ c * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h hc
  have h7 : ρ * (T : ℝ) ^ q =
      (n : ℝ) ^ q * (((T : ℝ) / n) ^ (q - 2) * ((1 - (n : ℝ)⁻¹) / (1 - (T : ℝ)⁻¹))) := by
    rw [Real.div_rpow hT0.le hn0.le, Real.rpow_sub hT0, Real.rpow_sub hn0, Real.rpow_two,
      Real.rpow_two, hρ]
    have : (n : ℝ) ^ q ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
    field_simp
  rw [← h7]
  linear_combination h5 + h6

/-- The bound of Section 2.1 without the asymptotic formula (2): for every `ε > 0` and every large
`n`, `ℰ_{s,Λ}(n) ≤ 2π^{d/2} |Λ|⁻¹ / (Γ(s/2) (d - s)) n² + (A_{s,d} |Λ|^{-s/d} + ε) n^{1+s/d}`. -/
theorem minEnergy_le_constA (b : Basis (Fin d) ℝ (Euc d)) (hs : 0 < s) (hsd : s < d) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, minEnergy (latticeOf b) s n ≤ meanConst (latticeOf b) s * (n : ℝ) ^ 2 +
      (constA d s * ZLattice.covolume (latticeOf b) ^ (-(s / d)) + ε) * (n : ℝ) ^ (1 + s / d) := by
  have hd : 0 < d := by exact_mod_cast hs.trans hsd
  set c : ℝ := meanConst (latticeOf b) s with hc
  set K : ℝ := constA d s * ZLattice.covolume (latticeOf b) ^ (-(s / d))
  set q : ℝ := 1 + s / d
  set r : ℝ := (d * (ZLattice.covolume (latticeOf b))⁻¹ / sphereArea d) ^ (1 / (d : ℝ)) with hr
  obtain ⟨hv, hf⟩ := covolume_mul_volume_ball (latticeOf b) hs hsd hr
  obtain ⟨κ, hκ⟩ := exists_frequencies b (isBounded_ball (x := (0 : Euc d)) (r := r))
  -- choice of the ratio `1 + δ` between the number of frequencies and `n`
  obtain ⟨δ, hδ, hδK⟩ := exists_pos_mul_rpow_lt (show K + ε / 4 < K + ε by linarith) (q - 2)
  set N : ℕ → ℕ := fun n ↦ ⌈(1 + δ) * n⌉₊
  set T : ℕ → ℕ := fun n ↦ (κ (N n)).card
  have hL : (0 : ℝ) < 1 + δ := by positivity
  have hN : Tendsto N atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hL)
  have htn : Tendsto (fun n ↦ (T n : ℝ) / n) atTop (𝓝 (1 + δ)) :=
    tendsto_comp_ceil_div (t := fun N ↦ (κ N).card)
      (tendsto_card_frequencies b hd isOpen_ball isBounded_ball hf hv hκ) hL
  have hlim := (tendsto_ratio_rpow_mul hL htn (q - 2)).const_mul (K + ε / 4)
  have hge : ∀ᶠ n : ℕ in atTop, n ≤ T n := by
    filter_upwards [htn.eventually_const_lt (show (1 : ℝ) < 1 + δ by linarith),
      eventually_gt_atTop 0] with n h hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact_mod_cast ((one_lt_div this).1 h).le
  have hc0 : 0 ≤ c := by
    have := Real.Gamma_pos_of_pos (half_pos hs)
    have := sub_pos.2 hsd
    have := Real.pi_pos
    have := ZLattice.covolume_pos (latticeOf b)
    rw [hc, meanConst]
    positivity
  filter_upwards [hN.eventually
      (eventually_minEnergy_card_le b hs hsd hr hκ (show 0 < ε / 4 by positivity)),
    hge, hlim.eventually_lt_const hδK, eventually_ge_atTop 2] with n h1 h2 h3 h4
  have h5 := le_of_div_mul_sub_one_le h4 h2 hc0 (minEnergy_div_mono (latticeOf b) hd hs h4 h2) h1
  rw [mul_left_comm] at h5
  have h6 := mul_le_mul_of_nonneg_left h3.le (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) q)
  linear_combination h5 + h6

/-- The bound of Hardin, Saff, Simanek and Su in Section 1.3: `C_{s,d} ≤ ζ_Λ(s)` if `|Λ| = 1`. -/
theorem HasSecondOrderTerm.le_epsteinZeta (b : Basis (Fin d) ℝ (Euc d)) (hs : 0 < s) (hsd : s < d)
    (hΛ : ZLattice.covolume (latticeOf b) = 1) {C : ℝ}
    (hC : HasSecondOrderTerm (latticeOf b) s C) :
    C ≤ (epsteinZeta (latticeOf b) s).re := by
  have hd : 0 < d := by exact_mod_cast hs.trans hsd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set Z : ℝ := (epsteinZeta (latticeOf b) s).re with hZ
  set c : ℝ := meanConst (latticeOf b) s with hc
  set q : ℝ := 1 + s / d with hq
  set n : ℕ → ℕ := fun m ↦ m ^ d with hn
  have hntop : Tendsto n atTop atTop := tendsto_pow_atTop hd.ne'
  have hnr : Tendsto (fun m ↦ (n m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hntop
  -- the energy of the points of `m⁻¹ Λ`
  have hle : ∀ m : ℕ, 0 < m →
      minEnergy (latticeOf b) s (n m) ≤ c * (n m : ℝ) ^ 2 + Z * (n m : ℝ) ^ q -
        (n m : ℝ) * (Z + c) := by
    intro m hm
    obtain ⟨ω, hω, -, -, hE⟩ := exists_energy_division_points b hm hsd
    have h := ciInf_le (bddBelow_energy (latticeOf b) hs (m ^ d)) ⟨ω, hω⟩
    refine h.trans_eq ?_
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have h1 : (n m : ℝ) ^ q = (n m : ℝ) * (m : ℝ) ^ s := by
      have h2 : (n m : ℝ) = (m : ℝ) ^ (d : ℝ) := by
        rw [Real.rpow_natCast]
        simp [hn]
      rw [hq, Real.rpow_add (by rw [h2]; positivity), Real.rpow_one, h2,
        ← Real.rpow_mul hm0.le, mul_div_cancel₀ _ hd'.ne']
    change energy (latticeOf b) s ω = _
    rw [hE, h1]
    simp only [hn, hZ, hc]
    ring
  -- comparison with the asymptotic formula
  have h2 : Tendsto (fun m ↦ (minEnergy (latticeOf b) s (n m) -
        (c * (n m : ℝ) ^ 2 + C * (n m : ℝ) ^ q)) / (n m : ℝ) ^ q) atTop (𝓝 0) := by
    have h := (hC.comp_tendsto hntop).tendsto_div_nhds_zero
    simpa only [Function.comp_def, hΛ, Real.one_rpow, mul_one, ← hc, ← hq] using h
  have h3 : Tendsto (fun m ↦ Z - (Z + c) * (n m : ℝ) ^ (-(s / d))) atTop (𝓝 Z) := by
    have h := (((tendsto_rpow_neg_atTop (div_pos hs hd')).comp hnr).const_mul (Z + c)).const_sub Z
    rwa [mul_zero, sub_zero] at h
  have h4 := le_of_tendsto_of_tendsto (h2.const_add C) h3 (by
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hn0 : (0 : ℝ) < n m := by exact_mod_cast pow_pos hm d
    have hq0 : (0 : ℝ) < (n m : ℝ) ^ q := Real.rpow_pos_of_pos hn0 _
    have h5 : (n m : ℝ) ^ (-(s / d)) * (n m : ℝ) ^ q = n m := by
      rw [← Real.rpow_add hn0, hq, show -(s / d) + (1 + s / d) = 1 by ring, Real.rpow_one]
    have h6 := hle m hm
    rw [← le_sub_iff_add_le', div_le_iff₀ hq0]
    linear_combination h6 + (Z + c) * h5)
  rwa [add_zero] at h4

/-- Section 1.3: `C_{s,d} < 0`. -/
theorem HasSecondOrderTerm.neg (b : Basis (Fin d) ℝ (Euc d)) (hs : 0 < s) (hsd : s < d) {C : ℝ}
    (hC : HasSecondOrderTerm (latticeOf b) s C) : C < 0 :=
  (HasSecondOrderTerm.le_constA b hs hsd hC).trans_lt (constA_neg hs hsd)

/-! ### Remark 2 -/

/-- `A_{0,d} = -1`. -/
theorem constA_zero (hd : 0 < d) : constA d 0 = -1 := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := Gamma_half_mul_Gamma_half_add_one d
  rw [← Real.Gamma_nat_eq_factorial] at h1
  have h2 : Real.Gamma ((d : ℝ) / 2 + 1) = (d : ℝ) / 2 * Real.Gamma ((d : ℝ) / 2) :=
    Real.Gamma_add_one (by positivity)
  have : Real.Gamma (((d : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h4 : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h5 : Real.Gamma ((d : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h6 : √π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h7 : Real.Gamma (((d : ℝ) + 1) / 2) =
      Real.Gamma ((d : ℝ) + 1) * (2 ^ d)⁻¹ * √π / Real.Gamma ((d : ℝ) / 2 + 1) := by
    rw [eq_div_iff (by rw [h2]; positivity), h1]
  simp only [constA, sub_zero, zero_div, zero_add, add_zero, Real.rpow_zero, mul_one,
    Real.Gamma_one, Real.Gamma_one_half_eq]
  rw [h7, h2]
  field_simp
  ring

/-- The residue of `A_{s,d}` at `d` is `ω_{d-1}`. -/
theorem tendsto_sub_mul_constA (hd : 0 < d) :
    Tendsto (fun s : ℝ ↦ (s - d) * constA d s) (𝓝[≠] (d : ℝ)) (𝓝 (sphereArea d)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hπ := Real.pi_pos
  have : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hω : 0 < sphereArea d := sphereArea_pos hd
  set B : ℝ := 2 * π * (d / sphereArea d) ^ (1 / (d : ℝ)) with hB
  have hB0 : 0 < B := by
    have := Real.rpow_pos_of_pos (div_pos hd' hω) (1 / (d : ℝ))
    positivity
  set g : ℝ → ℝ := fun s ↦ d * B ^ s *
    (2 * Real.Gamma ((d - s) / 2 + 1) * Real.Gamma (d + 1) * Real.Gamma ((s + 1) / 2) /
      (2 ^ (d + 1) * Real.Gamma ((d : ℝ) / 2 + 1) * Real.Gamma (s / 2 + 1) *
        Real.Gamma ((d + s) / 2 + 1) * Real.Gamma (((d : ℝ) + 1) / 2))) with hg
  have hcont : ContinuousAt g d := by
    have hΓ : ∀ f : ℝ → ℝ, ContinuousAt f d → 0 < f d →
        ContinuousAt (fun s ↦ Real.Gamma (f s)) d := fun f hf h0 ↦
      (Real.differentiableAt_Gamma fun m ↦ by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        intro h
        linarith).continuousAt.comp (f := f) hf
    have h1 := hΓ (fun s ↦ (d - s) / 2 + 1) (by fun_prop) (by simp)
    have h2 := hΓ (fun s ↦ (s + 1) / 2) (by fun_prop) (by positivity)
    have h3 := hΓ (fun s ↦ s / 2 + 1) (by fun_prop) (by positivity)
    have h4 := hΓ (fun s ↦ (d + s) / 2 + 1) (by fun_prop) (by positivity)
    have h5 : ContinuousAt (fun s : ℝ ↦ B ^ s) d := Real.continuousAt_const_rpow hB0.ne'
    have : 0 < Real.Gamma ((d + d) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    have : 0 < Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
    refine (continuousAt_const.mul h5).mul (ContinuousAt.div ?_ ?_ ?_)
    · exact ((continuousAt_const.mul h1).mul continuousAt_const).mul h2
    · exact ((continuousAt_const.mul h3).mul h4).mul continuousAt_const
    · positivity
  have hval : g d = sphereArea d := by
    have h1 : Real.Gamma (((d : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have h2 : Real.Gamma ((d : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have h3 : π ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hπ _).ne'
    have h4 : (π ^ ((d : ℝ) / 2)) ^ 2 = π ^ d := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hπ.le, ← Real.rpow_natCast π d]
      congr 1
      push_cast
      ring
    have h5 : B ^ (d : ℝ) = 2 ^ d * π ^ d * (d / sphereArea d) := by
      rw [Real.rpow_natCast, hB, mul_pow, mul_pow, one_div,
        Real.rpow_inv_natCast_pow (div_pos hd' hω).le hd.ne']
    have h6 : (d : ℝ) / sphereArea d = Real.Gamma ((d : ℝ) / 2 + 1) / π ^ ((d : ℝ) / 2) := by
      unfold sphereArea
      field_simp
    simp only [hg, sub_self, zero_div, zero_add, Real.Gamma_one,
      show ((d : ℝ) + d) / 2 = d by ring]
    rw [h5, h6, sphereArea, ← h4]
    field_simp
    ring
  rw [← hval]
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ d)
  have h1 : ((d : ℝ) - s) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.2 hs.symm) two_ne_zero
  simp only [hg, constA, ← hB, Real.Gamma_add_one h1]
  ring

end PeriodicRiesz
