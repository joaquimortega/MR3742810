/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Dpp.Process
public import PeriodicRiesz.Potential.Fourier

/-!
# The expected energy

Formula (3), Theorem 1 and Remark 1 of the paper.

## Implementation notes

* NOTEBOOK: the paper applies Proposition 1, stated for `f ≥ 0`, to `f(x, y) = F_{s,Λ}(x - y)`,
  which changes sign. The step is justified by `proposition1_real`, because `F_{s,Λ}` is integrable
  on the torus for `0 < s < d`.
-/

public section

open MeasureTheory Metric Set Filter Module Topology
open scoped ENNReal Real

namespace PeriodicRiesz

variable {d : ℕ} (b : Basis (Fin d) ℝ (Euc d)) {s : ℝ}

private lemma latticeKernel_self (κ : Finset (Euc d)) (u : Euc d) :
    latticeKernel κ u u = κ.card := by
  simp [latticeKernel]

private lemma latticeKernel_sub_zero (κ : Finset (Euc d)) (u v : Euc d) :
    latticeKernel κ u v = latticeKernel κ (u - v) 0 := by
  simp only [latticeKernel, sub_zero]

private lemma norm_latticeKernel_le (κ : Finset (Euc d)) (u v : Euc d) :
    ‖latticeKernel κ u v‖ ≤ κ.card := by
  refine (norm_sum_le _ _).trans_eq ?_
  simp [Complex.norm_exp]

private lemma continuous_latticeKernel (κ : Finset (Euc d)) :
    Continuous fun p : Euc d × Euc d ↦ latticeKernel κ p.1 p.2 := by
  unfold latticeKernel
  fun_prop

private lemma intensityTwo_latticeKernel (κ : Finset (Euc d)) (p : Euc d × Euc d) :
    intensityTwo (latticeKernel κ) p =
      (κ.card : ℝ) ^ 2 - ‖latticeKernel κ p.1 p.2‖ ^ 2 := by
  simp only [intensityTwo, latticeKernel_self, Complex.natCast_re, sq]

/-- `K(·, 0)` is `Λ`-periodic. -/
private lemma latticeKernel_add_mem {κ : Finset (Euc d)}
    (hκ : (κ : Set (Euc d)) ⊆ dualLattice (latticeOf b)) {v : Euc d} (hv : v ∈ latticeOf b)
    (x : Euc d) : latticeKernel κ (x + v) 0 = latticeKernel κ x 0 := by
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  obtain ⟨n, hn⟩ := hκ hw v hv
  rw [sub_zero, sub_zero, inner_add_left, real_inner_comm w v, hn, Complex.ofReal_add, mul_add,
    Complex.exp_add, Complex.ofReal_intCast, mul_comm _ (n : ℂ),
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The real part of `F_{s,Λ}`. -/
private noncomputable def rieszRe (s : ℝ) (u : Euc d) : ℝ :=
  (periodicRiesz (latticeOf b) s u).re

private lemma periodicRiesz_eq_ofReal (u : Euc d) :
    periodicRiesz (latticeOf b) s u = (rieszRe b s u : ℂ) :=
  Complex.ext rfl (by simp [periodicRiesz_im])

private lemma rieszRe_add_mem {v : Euc d} (hv : v ∈ latticeOf b) (x : Euc d) :
    rieszRe b s (x + v) = rieszRe b s x := by
  rw [rieszRe, periodicRiesz_add_mem (s : ℂ) x hv, rieszRe]

private lemma rieszRe_sub (u v : Euc d) : rieszRe b s (u - v) = rieszRe b s (v + -u) := by
  rw [rieszRe, rieszRe, ← periodicRiesz_neg, neg_sub, sub_eq_add_neg]

private lemma measurable_rieszRe : Measurable (rieszRe b s) :=
  Complex.measurable_re.comp (measurable_periodicRiesz _)

private lemma integrable_rieszRe (hs : 0 < s) (hsd : s < d) :
    Integrable (rieszRe b s) (torusMeasure b) :=
  (integrable_periodicRiesz b hs hsd).re

private lemma integrable_rieszRe_sub (hs : 0 < s) (hsd : s < d) :
    Integrable (fun p : Euc d × Euc d ↦ rieszRe b s (p.1 - p.2))
      ((torusMeasure b).prod (torusMeasure b)) := by
  have hm : Measurable fun p : Euc d × Euc d ↦ rieszRe b s (p.1 - p.2) :=
    (measurable_rieszRe b).comp (measurable_fst.sub measurable_snd)
  refine (integrable_prod_iff' hm.aestronglyMeasurable).2
    ⟨.of_forall fun v ↦ ?_, ?_⟩
  · simp only [sub_eq_add_neg]
    exact integrable_torusMeasure_add_right b (fun w hw x ↦ rieszRe_add_mem b hw x)
      (integrable_rieszRe b hs hsd) _
  · refine (integrable_const (∫ u, ‖rieszRe b s u‖ ∂torusMeasure b)).congr
      (.of_forall fun v ↦ ?_)
    simp only [sub_eq_add_neg]
    exact (integral_torusMeasure_add_right b (f := fun u ↦ ‖rieszRe b s u‖)
      (fun w hw x ↦ by rw [rieszRe_add_mem b hw]) (-v)).symm

private lemma integrable_normSq_mul_rieszRe_sub (hs : 0 < s) (hsd : s < d)
    (κ : Finset (Euc d)) :
    Integrable (fun p : Euc d × Euc d ↦ ‖latticeKernel κ p.1 p.2‖ ^ 2 * rieszRe b s (p.1 - p.2))
      ((torusMeasure b).prod (torusMeasure b)) := by
  refine (integrable_rieszRe_sub b hs hsd).bdd_mul (c := (κ.card : ℝ) ^ 2)
    ((continuous_latticeKernel κ).norm.pow 2).aestronglyMeasurable (.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_latticeKernel_le κ _ _) 2

private lemma integrable_intensityTwo_mul (hs : 0 < s) (hsd : s < d) (κ : Finset (Euc d)) :
    Integrable (fun p ↦ intensityTwo (latticeKernel κ) p * rieszRe b s (p.1 - p.2))
      ((torusMeasure b).prod (torusMeasure b)) := by
  refine (((integrable_rieszRe_sub b hs hsd).const_mul ((κ.card : ℝ) ^ 2)).sub
    (integrable_normSq_mul_rieszRe_sub b hs hsd κ)).congr (.of_forall fun p ↦ ?_)
  simp only [Pi.sub_apply, intensityTwo_latticeKernel, sub_mul]

private lemma proposition1_energy (hs : 0 < s) (hsd : s < d) {κ : Finset (Euc d)}
    (hκ : (κ : Set (Euc d)) ⊆ dualLattice (latticeOf b)) :
    Integrable (energy (latticeOf b) s)
        (dppMeasure (torusMeasure b) (latticeKernel κ) κ.card) ∧
      ∫ ω, energy (latticeOf b) s ω ∂dppMeasure (torusMeasure b) (latticeKernel κ) κ.card =
        ∫ p, intensityTwo (latticeKernel κ) p * rieszRe b s (p.1 - p.2)
          ∂(torusMeasure b).prod (torusMeasure b) := by
  obtain ⟨hK, hn⟩ := isProjectionKernel_latticeKernel b hκ
  exact proposition1_real hK hn (f := fun p ↦ rieszRe b s (p.1 - p.2))
    (integrable_intensityTwo_mul b hs hsd κ)

/-- The energy is integrable for the determinantal process of a lattice kernel. -/
theorem integrable_energy_dppMeasure (hs : 0 < s) (hsd : s < d) {κ : Finset (Euc d)}
    (hκ : (κ : Set (Euc d)) ⊆ dualLattice (latticeOf b)) :
    Integrable (energy (latticeOf b) s)
      (dppMeasure (torusMeasure b) (latticeKernel κ) κ.card) := by
  exact (proposition1_energy b hs hsd hκ).1

/-- The first formula of Section 2: `𝔼 E_{s,Λ}(ω) = ∫_{Ω²} (K(u, u) K(v, v) - |K(u, v)|²)
F_{s,Λ}(u - v) dμ(u) dμ(v)`. -/
theorem integral_energy_dppMeasure (hs : 0 < s) (hsd : s < d) {κ : Finset (Euc d)}
    (hκ : (κ : Set (Euc d)) ⊆ dualLattice (latticeOf b)) :
    ∫ ω, energy (latticeOf b) s ω ∂dppMeasure (torusMeasure b) (latticeKernel κ) κ.card =
      ∫ p : Euc d × Euc d, ((latticeKernel κ p.1 p.1 * latticeKernel κ p.2 p.2).re -
          ‖latticeKernel κ p.1 p.2‖ ^ 2) * (periodicRiesz (latticeOf b) s (p.1 - p.2)).re
        ∂(torusMeasure b).prod (torusMeasure b) := by
  rw [(proposition1_energy b hs hsd hκ).2]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp [intensityTwo_latticeKernel, latticeKernel_self, rieszRe, sq]

/-- **Formula (3).** `𝔼 E_{s,Λ}(ω) = 2π^{d/2} |Λ|⁻¹ / (Γ(s/2) (d - s)) t² - ∫_Ω |K(u, 0)|²
F_{s,Λ}(u) dμ(u)`, where `t` is the number of points. -/
theorem integral_energy_dppMeasure_eq_sub (hs : 0 < s) (hsd : s < d) {κ : Finset (Euc d)}
    (hκ : (κ : Set (Euc d)) ⊆ dualLattice (latticeOf b)) :
    ∫ ω, energy (latticeOf b) s ω ∂dppMeasure (torusMeasure b) (latticeKernel κ) κ.card =
      meanConst (latticeOf b) s * (κ.card : ℝ) ^ 2 -
        ∫ u, ‖latticeKernel κ u 0‖ ^ 2 * (periodicRiesz (latticeOf b) s u).re ∂torusMeasure b := by
  have h1 : ∫ p, rieszRe b s (p.1 - p.2) ∂(torusMeasure b).prod (torusMeasure b) =
      meanConst (latticeOf b) s := by
    rw [integral_prod _ (integrable_rieszRe_sub b hs hsd)]
    have h : ∀ u, ∫ v, rieszRe b s (u - v) ∂torusMeasure b = meanConst (latticeOf b) s := by
      intro u
      simp_rw [rieszRe_sub b u]
      rw [integral_torusMeasure_add_right b (fun w hw x ↦ rieszRe_add_mem b hw x),
        ← Complex.ofReal_inj, ← integral_complex_ofReal]
      simp_rw [← periodicRiesz_eq_ofReal]
      exact integral_periodicRiesz b hs hsd
    simp [h]
  have h2 : ∫ p, ‖latticeKernel κ p.1 p.2‖ ^ 2 * rieszRe b s (p.1 - p.2)
        ∂(torusMeasure b).prod (torusMeasure b) =
      ∫ u, ‖latticeKernel κ u 0‖ ^ 2 * rieszRe b s u ∂torusMeasure b := by
    rw [integral_prod_symm _ (integrable_normSq_mul_rieszRe_sub b hs hsd κ)]
    have h : ∀ v, ∫ u, ‖latticeKernel κ u v‖ ^ 2 * rieszRe b s (u - v) ∂torusMeasure b =
        ∫ u, ‖latticeKernel κ u 0‖ ^ 2 * rieszRe b s u ∂torusMeasure b := by
      intro v
      have hper : ∀ w ∈ latticeOf b, ∀ x, ‖latticeKernel κ (x + w) 0‖ ^ 2 * rieszRe b s (x + w) =
          ‖latticeKernel κ x 0‖ ^ 2 * rieszRe b s x := fun w hw x ↦ by
        rw [latticeKernel_add_mem b hκ hw, rieszRe_add_mem b hw]
      refine Eq.trans ?_ (integral_torusMeasure_add_right b hper (-v))
      simp only [← sub_eq_add_neg, ← latticeKernel_sub_zero]
    simp [h]
  rw [(proposition1_energy b hs hsd hκ).2]
  simp_rw [intensityTwo_latticeKernel, sub_mul]
  rw [integral_sub ((integrable_rieszRe_sub b hs hsd).const_mul _)
    (integrable_normSq_mul_rieszRe_sub b hs hsd κ), integral_const_mul, h1, h2, mul_comm]
  rfl

/-- **Theorem 1.** The expected energy of the determinantal process with kernel
`K(u, v) = ∑_{w ∈ κ} e^{2πi⟨u - v, w⟩}`, for a finite set `κ ⊆ Λ^*` with `t` points and `0 < s < d`:
`2π^{d/2} / (Γ(s/2) (d - s) |Λ|) (t² - t) -
  π^{s-d/2} Γ((d-s)/2) / (Γ(s/2) |Λ|) ∑_{w ≠ w'} |w - w'|^{s-d}`. -/
theorem theorem1 (hs : 0 < s) (hsd : s < d) {κ : Finset (Euc d)}
    (hκ : (κ : Set (Euc d)) ⊆ dualLattice (latticeOf b)) :
    ∫ ω, energy (latticeOf b) s ω ∂dppMeasure (torusMeasure b) (latticeKernel κ) κ.card =
      2 * π ^ ((d : ℝ) / 2) / (Real.Gamma (s / 2) * (d - s) * ZLattice.covolume (latticeOf b)) *
          ((κ.card : ℝ) ^ 2 - κ.card) -
        π ^ (s - (d : ℝ) / 2) * Real.Gamma ((d - s) / 2) /
            (Real.Gamma (s / 2) * ZLattice.covolume (latticeOf b)) *
          ∑ w ∈ κ, ∑ w' ∈ κ with w' ≠ w, 1 / ‖w - w'‖ ^ (d - s) := by
  set C : ℝ := fourierConst d s * (ZLattice.covolume (latticeOf b))⁻¹ with hC
  set M : ℝ := meanConst (latticeOf b) s with hM
  set e : Euc d → Euc d → ℂ :=
    fun η u ↦ Complex.exp (2 * π * Complex.I * (inner ℝ u η : ℝ)) with he
  have hint : ∀ η, Integrable (fun u ↦ periodicRiesz (latticeOf b) s u * e η u)
      (torusMeasure b) := fun η ↦ by
    refine (integrable_periodicRiesz b hs hsd).mul_bdd (c := 1) ?_ (.of_forall fun u ↦ ?_)
    · exact (by fun_prop : Continuous (e η)).aestronglyMeasurable
    · simp [he, Complex.norm_exp]
  have hsq : ∀ u, ((‖latticeKernel κ u 0‖ ^ 2 * (periodicRiesz (latticeOf b) s u).re : ℝ) : ℂ) =
      ∑ w ∈ κ, ∑ w' ∈ κ, periodicRiesz (latticeOf b) s u * e (w - w') u := by
    intro u
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', latticeKernel, map_sum,
      Finset.sum_mul_sum, ← rieszRe, ← periodicRiesz_eq_ofReal, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w' _ ↦ ?_
    rw [mul_comm, he]
    simp only [sub_zero, ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal,
      Complex.conj_I, map_ofNat, inner_sub_right, Complex.ofReal_sub]
    ring_nf
  have hcoef : ∀ w ∈ κ, ∀ w' ∈ κ,
      ∫ u, periodicRiesz (latticeOf b) s u * e (w - w') u ∂torusMeasure b =
        if w' = w then (M : ℂ) else ((C * (1 / ‖w - w'‖ ^ (d - s)) : ℝ) : ℂ) := by
    intro w hw w' hw'
    split_ifs with h
    · have h1 : ∀ u, e (w - w') u = 1 := fun u ↦ by simp [he, h]
      simp_rw [h1, mul_one]
      exact integral_periodicRiesz b hs hsd
    · rw [he, integral_periodicRiesz_mul_exp b hs hsd (sub_mem (hκ hw) (hκ hw'))
        (sub_ne_zero.2 (Ne.symm h)), hC, one_div]
  have hsum : ∫ u, ‖latticeKernel κ u 0‖ ^ 2 * (periodicRiesz (latticeOf b) s u).re
        ∂torusMeasure b =
      M * κ.card + C * ∑ w ∈ κ, ∑ w' ∈ κ with w' ≠ w, 1 / ‖w - w'‖ ^ (d - s) := by
    rw [← Complex.ofReal_inj, ← integral_complex_ofReal]
    simp_rw [hsq]
    rw [integral_finsetSum _ fun w _ ↦ integrable_finsetSum _ fun w' _ ↦ hint _]
    have h : ∀ w ∈ κ,
        ∫ u, ∑ w' ∈ κ, periodicRiesz (latticeOf b) s u * e (w - w') u ∂torusMeasure b =
          (M : ℂ) + ((C * ∑ w' ∈ κ with w' ≠ w, 1 / ‖w - w'‖ ^ (d - s) : ℝ) : ℂ) := by
      intro w hw
      rw [integral_finsetSum _ fun w' _ ↦ hint _, Finset.sum_congr rfl (hcoef w hw),
        Finset.sum_ite, Finset.filter_eq', ite_eq_left hw, Finset.sum_singleton, Finset.mul_sum,
        Complex.ofReal_sum]
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Complex.ofReal_sum, ← Finset.mul_sum]
    push_cast
    ring
  have hM' : 2 * π ^ ((d : ℝ) / 2) / (Real.Gamma (s / 2) * (d - s) *
      ZLattice.covolume (latticeOf b)) = M := by
    rw [hM, meanConst]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hC' : π ^ (s - (d : ℝ) / 2) * Real.Gamma ((d - s) / 2) /
      (Real.Gamma (s / 2) * ZLattice.covolume (latticeOf b)) = C := by
    rw [hC, fourierConst]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [integral_energy_dppMeasure_eq_sub b hs hsd hκ, hsum, ← hM, hM', hC']
  ring

/-- **Remark 1.** The expected energy of `n` independent uniform points of `Ω` is
`2π^{d/2} |Λ|⁻¹ / (Γ(s/2) (d - s)) (n² - n)`. -/
theorem integral_energy_uniform (hs : 0 < s) (hsd : s < d) (n : ℕ) :
    ∫ ω : Fin n → Euc d, energy (latticeOf b) s ω ∂Measure.pi (fun _ ↦ torusMeasure b) =
      meanConst (latticeOf b) s * ((n : ℝ) ^ 2 - n) := by
  have hpair : ∀ k j : Fin n, k ≠ j →
      MeasurePreserving (fun ω : Fin n → Euc d ↦ (ω k, ω j))
        (Measure.pi fun _ ↦ torusMeasure b) ((torusMeasure b).prod (torusMeasure b)) := by
    intro k j hkj
    have hind : ProbabilityTheory.iIndepFun (fun i (ω : Fin n → Euc d) ↦ ω i)
        (Measure.pi fun _ ↦ torusMeasure b) :=
      ProbabilityTheory.iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
    refine ⟨(measurable_pi_apply k).prodMk (measurable_pi_apply j), ?_⟩
    rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      (measurable_pi_apply k).aemeasurable (measurable_pi_apply j).aemeasurable).1
        (hind.indepFun hkj),
      (measurePreserving_eval (fun _ ↦ torusMeasure b) k).map_eq,
      (measurePreserving_eval (fun _ ↦ torusMeasure b) j).map_eq]
  have hf := integrable_rieszRe_sub b hs hsd
  have hint : ∀ k j : Fin n, k ≠ j →
      Integrable (fun ω : Fin n → Euc d ↦ rieszRe b s (ω k - ω j))
        (Measure.pi fun _ ↦ torusMeasure b) := fun k j hkj ↦
    (hpair k j hkj).integrable_comp_of_integrable hf
  have hval : ∀ k j : Fin n, k ≠ j →
      ∫ ω, rieszRe b s (ω k - ω j) ∂Measure.pi (fun _ ↦ torusMeasure b) =
        meanConst (latticeOf b) s := by
    intro k j hkj
    have h := integral_map (hpair k j hkj).measurable.aemeasurable
      (f := fun p : Euc d × Euc d ↦ rieszRe b s (p.1 - p.2))
      (by rw [(hpair k j hkj).map_eq]; exact hf.aestronglyMeasurable)
    rw [(hpair k j hkj).map_eq] at h
    rw [← h, ← Complex.ofReal_inj, ← integral_complex_ofReal,
      ← integral_integral_periodicRiesz_sub b hs hsd, integral_prod _ hf.ofReal]
    simp_rw [← periodicRiesz_eq_ofReal]
  have hne : ∀ k : Fin n, ∀ j ∈ Finset.univ.filter (fun j ↦ j ≠ k), k ≠ j := fun k j hj ↦
    (Finset.mem_filter.1 hj).2.symm
  change ∫ ω, ∑ k, ∑ j with j ≠ k, rieszRe b s (ω k - ω j)
    ∂Measure.pi (fun _ ↦ torusMeasure b) = _
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j hj ↦ hint k j (hne k j hj)]
  have h : ∀ k : Fin n, ∫ ω, ∑ j with j ≠ k, rieszRe b s (ω k - ω j)
      ∂Measure.pi (fun _ ↦ torusMeasure b) = ((n : ℝ) - 1) * meanConst (latticeOf b) s := by
    intro k
    rw [integral_finsetSum _ fun j hj ↦ hint k j (hne k j hj),
      Finset.sum_congr rfl fun j hj ↦ hval k j (hne k j hj), Finset.sum_const, nsmul_eq_mul,
      Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
      Fintype.card_fin, Nat.cast_pred k.pos]
  rw [Finset.sum_congr rfl fun k _ ↦ h k, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- **Remark 1.** The expected energy of the determinantal process is at most the one of the same
number of independent uniform points. -/
theorem integral_energy_dppMeasure_le_uniform (hs : 0 < s) (hsd : s < d) {κ : Finset (Euc d)}
    (hκ : (κ : Set (Euc d)) ⊆ dualLattice (latticeOf b)) :
    ∫ ω, energy (latticeOf b) s ω ∂dppMeasure (torusMeasure b) (latticeKernel κ) κ.card ≤
      ∫ ω : Fin κ.card → Euc d, energy (latticeOf b) s ω
        ∂Measure.pi (fun _ ↦ torusMeasure b) := by
  rw [theorem1 b hs hsd hκ, integral_energy_uniform b hs hsd]
  have : (0 : ℝ) < d - s := by linarith
  have hcov : 0 < ZLattice.covolume (latticeOf b) := ZLattice.covolume_pos _ _
  have : 0 < Real.Gamma (s / 2) := Real.Gamma_pos_of_pos (by positivity)
  have : 0 < Real.Gamma ((d - s) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hM : 2 * π ^ ((d : ℝ) / 2) / (Real.Gamma (s / 2) * (d - s) *
      ZLattice.covolume (latticeOf b)) = meanConst (latticeOf b) s := by
    rw [meanConst]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hM]
  refine sub_le_self _ (mul_nonneg (by positivity) ?_)
  exact Finset.sum_nonneg fun w _ ↦ Finset.sum_nonneg fun w' _ ↦ by positivity

/-- **Remark 1**, two points: among the sets `κ = {w, w'} ⊆ Λ^*` the sum of Theorem 1 is maximal
exactly when `w - w'` is a shortest nonzero vector of `Λ^*`. (The equivalence does not need that
`w` and `w'` are in `Λ^*`.) -/
theorem sum_pair_maximal_iff (hsd : s < d) {w w' : Euc d} (hne : w ≠ w') :
    (∀ z ∈ dualLattice (latticeOf b), ∀ z' ∈ dualLattice (latticeOf b), z ≠ z' →
        ∑ p ∈ {z, z'}, ∑ q ∈ {z, z'} with q ≠ p, 1 / ‖p - q‖ ^ (d - s) ≤
          ∑ p ∈ {w, w'}, ∑ q ∈ {w, w'} with q ≠ p, 1 / ‖p - q‖ ^ (d - s)) ↔
      ∀ z ∈ dualLattice (latticeOf b), z ≠ 0 → ‖w - w'‖ ≤ ‖z‖ := by
  have hpair : ∀ z z' : Euc d, z ≠ z' →
      ∑ p ∈ {z, z'}, ∑ q ∈ {z, z'} with q ≠ p, 1 / ‖p - q‖ ^ (d - s) =
        2 / ‖z - z'‖ ^ (d - s) := by
    intro z z' h
    rw [Finset.sum_pair h, Finset.sum_filter, Finset.sum_filter, Finset.sum_pair h,
      Finset.sum_pair h]
    simp only [ne_eq, not_true_eq_false, ite_false, h, h.symm, not_false_eq_true, ite_true,
      zero_add, add_zero, norm_sub_rev z' z]
    ring
  have hle : ∀ x y : Euc d, x ≠ 0 → y ≠ 0 →
      (2 / ‖x‖ ^ (d - s) ≤ 2 / ‖y‖ ^ (d - s) ↔ ‖y‖ ≤ ‖x‖) := by
    intro x y hx hy
    have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
    rw [div_le_div_iff_of_pos_left two_pos (Real.rpow_pos_of_pos hx' _)
        (Real.rpow_pos_of_pos hy' _),
      Real.rpow_le_rpow_iff hy'.le hx'.le (by linarith)]
  rw [hpair w w' hne]
  constructor
  · intro h z hz hz0
    have h1 := h z hz 0 (zero_mem _) hz0
    rwa [hpair z 0 hz0, sub_zero, hle z (w - w') hz0 (sub_ne_zero.2 hne)] at h1
  · intro h z hz z' hz' hzz
    rw [hpair z z' hzz, hle _ _ (sub_ne_zero.2 hzz) (sub_ne_zero.2 hne)]
    exact h _ (sub_mem hz hz') (sub_ne_zero.2 hzz)

end PeriodicRiesz
