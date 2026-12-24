# M08 — The bound for the minimal energy and Remark 2
File `UpperBound.lean`. Paper: Section 2.1 and Remark 2. The asymptotic formula (2) is a theorem of [9] (Hardin, Saff, Simanek, Su, Int. Math. Res. Not. 2017), 28 pages of potential theory with periodized Riesz kernels: its existence part is **not** proved. `HasSecondOrderTerm Λ s C` says "(2) holds with the constant `C`".
It is the definition of `C_{s,d}` in the paper, so the hypothesis only names the constant. `minEnergy_le_constA` is the same bound without this hypothesis.

* `bddBelow_energy`: `F ≥ -C` (`exists_le_periodicRiesz_re`), `energy ≥ -C n²`.
* `minEnergy_le_integral_energy`: the law `P` of the process is a probability, absolutely continuous with respect to `μ^n`; almost surely all `ω_i ∈ Ω` and the `ω_i` are different (`ae_injective_dppMeasure`), so `ω_i - ω_j ∉ Λ` for `i ≠ j` (two points of `Ω` equal modulo `Λ` are equal: `ZSpan.fract`/uniqueness in `isAddFundamentalDomain`).
  So `minEnergy ≤ energy ω` a.s. (`ciInf_le`, `bddBelow_energy`); integrate (`integrable_energy_dppMeasure`).
* `minEnergy_div_mono`: one step `n-1 → n`, `n ≥ 3`: for a configuration `ω` of `n` points, `∑_i E(ω without ω_i) = (n-2)E(ω)`, as each pair is counted `n-2` times (`Fin.succAbove`). So `(n-2)E(ω) ≥ n ℰ(n-1)`, `ℰ(n)/(n(n-1)) ≥ ℰ(n-1)/((n-1)(n-2))`. There are configurations as `d > 0` (needed because the infimum over the empty
  type is `0`; `le_ciInf` needs `Nonempty`): distinct small multiples of a vector of the basis.
* First a private lemma, the paper's route, for `D` open, bounded, `|∂D| = 0`, `|D||Λ| = 1`: let `κ_N` be the frequencies of `D` (`exists_frequencies`) and `t_N = #κ_N → ∞`. (2) along `t_N` and Proposition 2 give `C|Λ|^{-s/d}t_N^{1+s/d} + o ≤ -k|Λ|⁻¹I t_N^{1+s/d} + o`, with `k = fourierConst d s`. Divide: `C ≤ -k I |Λ|^{s/d-1}`.
* `secondOrderTerm_le_constA`: the private lemma with `D = B(0,r_d)`, `proposition3`, `integral_realBesselJ_sq` (the sphere has measure zero: `Measure.addHaar_sphere`).
* `secondOrderTerm_le_contEnergy` for bounded measurable `D` (the paper says "any bounded domain", which is more than Proposition 2 gives): from `secondOrderTerm_le_constA`, `proposition3`, `integral_realBesselJ_sq` and `contEnergy_le_ball`; complete proof in `scratch/rv2_b.lean` of the main worktree (copied to `blueprint/snippets/section21.lean`).
* `secondOrderTerm_neg`: `secondOrderTerm_le_constA` and `constA_neg`.
* `minEnergy_le_constA`: let `a = -constA d s·|Λ|^{-s/d} > 0`, `c = meanConst > 0`, `t_N` for the ball. Fix `0 < δ < 1`. For large `n` put `N = ⌈(1+δ)n⌉`; then `t = t_N ≥ n` and `t/n → 1+δ`. By monotonicity `ℰ(n) ≤ (n(n-1)/(t(t-1)))ℰ(t) ≤ (n(n-1)/(t(t-1)))(ct² - at^{1+s/d} + o(t^{1+s/d}))`.
  `n(n-1)t²/(t(t-1)) ≤ n²`, since `(n-1)/n ≤ (t-1)/t`; the rest is `n^{1+s/d}(-a(1+δ)^{s/d-1} + o(1))`. Choose `δ` with `a(1 - (1+δ)^{s/d-1}) < ε/2`.
* `secondOrderTerm_le_epsteinZeta` (quoted in the paper from [9, Corollary 3]). For `m ≥ 1` let `ω` run over representatives of `m⁻¹Λ/Λ`, `n = m^d` points `m⁻¹∑k_ib_i`, `0 ≤ k_i < m`. For each fixed point the differences with the others run over representatives of the nonzero classes, so the energy is `n(∑_{x∈R}F(x)) =
  n[(m^s-1)ζ_Λ(s) + (n-1)meanConst]` (`sum_periodicRiesz_division_points`) `= meanConst·n² + ζ_Λ(s)n^{1+s/d} - O(n)`. Compare with (2) along `n = m^d`.
* Remark 2. `constA_zero`: `d Γ(d/2)Γ(d+1)Γ(1/2)/(2^{d+1}Γ(d/2+1)²Γ((d+1)/2)) = 1` by the duplication formula and `Γ(d/2+1) = (d/2)Γ(d/2)`. `constA_neg`: all the Gamma factors are positive for `0 < s < d`.
  `tendsto_sub_mul_constA`: `(s-d)Γ((d-s)/2) = -2·((d-s)/2)Γ((d-s)/2) = -2Γ((d-s)/2+1) → -2`; the rest is continuous at `s = d`; the limit is `2d(2π)^d(d/ω_{d-1})Γ(d+1)Γ((d+1)/2)/(2^{d+1}Γ(d/2+1)²Γ(d+1)Γ((d+1)/2)) = dπ^d·(d/ω_{d-1})/Γ(d/2+1)² = ω_{d-1}`, as `d/ω_{d-1} = Γ(d/2+1)/π^{d/2}`.

## Implementation notes
* `constA_neg` and `secondOrderTerm_le_constA` are stated before their uses; there are no auxiliary copies of them.
* `secondOrderTerm_le_contEnergy` is as described above; the file `blueprint/snippets/section21.lean` is not needed any more.
* `secondOrderTerm_le_epsteinZeta`: the points are indexed by `(ℤ/m)^d` (`exists_divisionPoints`); the sum of `F` over the nonzero classes is `re_sum_periodicRiesz_division_points`.
* `minEnergy_le_constA`: with `K = A_{s,d}|Λ|^{-s/d}`, the sign of `K` is not used. `δ > 0` is chosen with `(K + ε/4)(1+δ)^{s/d-1} < K + ε`, and `N = ⌈(1+δ)n⌉`.
  The steps are `eventually_minEnergy_card_le`, `tendsto_comp_ceil_div`, `tendsto_ratio_rpow_mul` and `le_of_div_mul_sub_one_le`.
