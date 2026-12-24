# Review rv2: potential, Epstein zeta function, upper bound (M02, M03, M08)

Reviewed: `blueprint/M02_Potential.md`, `M03_Epstein.md`, `M08_UpperBound.md`; `Potential/{Lattice,Basic,Fourier,Epstein}.lean`, `UpperBound.lean`; the definitions of `Defs.lean` that they use; PDF pp. 3–16.

**Independence.** I listed `scratch/audit.md` (the coordinator's errata list) by accident together with `GUIDE_impl.md`, so the errata below are not blind. I derived each one again; the items marked (new) are not in that list.

## Verdicts
| Module | Statements | Written proofs |
|---|---|---|
| Definitions used | correct, no change needed | – |
| M02 | all true as written; two redundant hypotheses `hd` | accept after correcting `not_summable_norm_rpow` (finding 1) |
| M03 | all true as written | accept |
| M08 | all true as written; one can be stronger (finding 2) | accept |

No blockers. One major, in a written proof and not in a statement.

## What was checked
* **By hand**: every statement and every step of the proofs, including the constants in the change of cut and the Terras estimate, and the cases `d = 0`, `n = 0, 1`, `m = 1`, `s = 0`, poles of `Γ`.
* **Lean** (`scratch/rv2_a.lean`, `rv2_b.lean`, both elaborate without errors):
  * `epsteinZeta` and `periodicRiesz` parse as intended (scope of `∑'`, casts), and in `minEnergy_div_mono` the subtraction is in `ℝ`;
  * `epsteinZeta Λ 0 = -1` and `periodicRiesz Λ 0 x = 0` by `simp`;
  * `0 < d` follows from `x ∉ Λ`; `tendsto_periodicRiesz_nhdsWithin` holds for `d = 0`;
  * from the present statements (still `sorry`): `C < 0`, and the bound of Section 2.1 for every bounded measurable `D`. So the interfaces M05/M06/M07/M08 fit.
* **mpmath** (20 digits, sums over `|k_i| ≤ 6`):
  * `ζ_ℤ(s) = 2ζ(s)` at `s = 0.3, 0.7, 3`; `periodicRiesz_eq_epsteinHurwitz_add` for `ℤ`, `s = 3`, `x = 0.3`;
  * the hexagonal lattice against its closed form at `s = 0.5, 1, 1.6`;
  * `sum_periodicRiesz_division_points` for a skew lattice of covolume 1.64, `m = 2, 3`, `s = 0.5, 1.3, 3.1`: at least 15 digits;
  * the residue `ω_{d-1}/|Λ|` (3.83121 against 3.83121; the printed `ω_1` is 6.28319);
  * `A_{0,d} = -1`, residue `ω_{d-1}`, `A_{s,d} < 0` on a grid, for `d = 1, 2, 3, 8, 24`.

## Junk values: no problem found
* `nearTerm s 0 = 0` for `Re s ≥ 0` (README says `Re s > 0`; the integral is also not absolutely convergent on `Re s = 0`). It enters only at points of `Λ`, which every statement excludes, or has as a null set, or tolerates (`exists_le_periodicRiesz_re`, `periodicRiesz_im`, `measurable_periodicRiesz`, periodicity, evenness).
* `Γ = 0` at its poles in Lean gives `1/Γ = 0`, the value of the entire function. So `differentiable_periodicRiesz`, `differentiableOn_epsteinZeta` and `sum_periodicRiesz_division_points` hold at `s = 0, -2, …` too.
* `minEnergy`: for `n = 0, 1` it is `0`. For `d > 0` the family is nonempty and, for `s > 0`, bounded below. For `d = 0`, `n ≥ 2` it is empty and the infimum is `0`; every theorem on `minEnergy` has `0 < d` or `0 < s < d`. `minEnergy_le_integral_energy` holds for `κ = ∅` (`0 ≤ 0`).
* `HasSecondOrderTerm`: the constant is unique for `s < d`, since `n^{1+s/d} → ∞`. The hypothesis is not vacuous, by the quoted theorem of [9].
* `integral_torusMeasure_add_right` is true for nonmeasurable `f`: `IsAddFundamentalDomain.setIntegral_eq` has no measurability hypothesis.

## Findings
1. **`not_summable_norm_rpow`, written proof: major.** From `|y| ≤ 2|x+v|` one gets `|x+v|^{-s} ≤ 2^s |y|^{-s}`, an upper bound, which cannot prove divergence. The alternative also points the wrong way: `ZLattice.ncard_closedBall_inter_isBigO` is an upper bound for the number of points, and a lower bound is needed.
   *Fix*: let `r = diam Ω`. If `|x+v| ≥ 2r` and `y ∈ x+v+Ω`, then `|y| ≥ |x+v| - r ≥ |x+v|/2`, so `|x+v|^{-s} ≥ 2^{-s}|y|^{-s}` for `0 < s ≤ d`. These sets cover `{|y| > 3r}`, so `∑_v |x+v|^{-s} ≥ 2^{-s}|Λ|⁻¹∫_{|y|>3r}|y|^{-s}dy = ∞`.
   Alternative by counting: `ZLattice.covolume.tendsto_card_div_pow'` (Mathlib) gives a two-sided asymptotic. The statement is true for all `x`, also `x ∈ Λ`, and all `s ≤ d`.
2. **`secondOrderTerm_le_contEnergy`, hypotheses: minor (faithfulness).** Section 2.1 says "`D` is any bounded domain such that `|D||Λ| = 1`", with no condition on the boundary. The Lean statement asks for `IsOpen D` and `volume (frontier D) = 0`. The stronger statement is true: `C ≤ A_{s,d}` with `contEnergy_le_ball`.
   *Fix*: replace `hD`, `hf` by `hD : MeasurableSet D`. Prove the ball first (keep the present version as a private lemma), then use `scratch/rv2_b.lean`, second example, which is a complete proof from `secondOrderTerm_le_constA`, `proposition3`, `integral_realBesselJ_sq` and `contEnergy_le_ball`.
   If the present statement is kept as the paper's route, add the general one next to it.
3. **Redundant `hd : 0 < d`: minor.**
   * `periodicRiesz_eq_epsteinHurwitz_add`: `hd` follows from `hx`. Remove it.
   * `tendsto_periodicRiesz_nhdsWithin`: true for `d = 0`, where `𝓝[≠] v = ⊥`, and the written proof does not use `hd`, so the linter will complain. Remove it.
   * `epsteinZeta_eq_tsum`: true for `d = 0` (both sides are `0`), and the written proof does not seem to use `hd`: `s ≠ 0` follows from `Re s > d ≥ 0`. Remove it if the proof goes through.
   * `tendsto_sub_mul_epsteinZeta`, `sum_periodicRiesz_division_points`, `tendsto_sub_mul_constA`: also true for `d = 0`, but the written proofs use `d ≠ 0` in places. Keep. `constA_zero` needs `hd` (`constA 0 0 = 0`).
4. **Coverage of Section 1.1: minor.** The convergence of `ζ_Λ(s; x)` for `s > d` is not stated, so the `tsum` in `epsteinHurwitz` could be junk for a reader.
   *Fix*: add `summable_norm_rpow_neg (hs : d < s.re) (x) : Summable fun v : Λ ↦ ‖((‖x + v‖ : ℝ) : ℂ) ^ (-s)‖`, from `ZLattice.summable_norm_sub_rpow` with `-x`. With `not_summable_norm_rpow` this is the full statement of the paper.
5. **Coverage, `Λ^* = (A^t)^{-1}ℤ^d` (Section 1.1): minor, optional.** One line from Tau Ceti: `ZLattice.dual_span_basis`. Suggested: `dualLattice (latticeOf b) = span ℤ (range (BilinForm.dualBasis …))`.
6. **Coverage of Section 1.3: minor, optional.**
   * `C_{s,d} < 0` is stated in the paper: add `secondOrderTerm_neg`, one line (`rv2_b.lean`, first example).
   * `ζ_ℤ(s) = 2ζ(s)`: for `d = 1`, `epsteinZeta (latticeOf (stdBasis 1)) s = 2 * riemannZeta s`, `s ≠ 1`, from `epsteinZeta_eq_tsum` and the identity theorem.
   * Not reasonable to formalize: existence of (2), `C_{s,1} = 2ζ(s)`, the conjectured values, Siegel's formula, Figure 1, the logarithmic case. The documentation should say so.
7. **`covolume_latticeOf`, `IsProbabilityMeasure`, written proof: minor.** `ZSpan.volume_fundamentalDomain` is only for `ι → ℝ`, not `Euc d`.
   *Fix*: use `ZSpan.measureReal_fundamentalDomain b volume b₀` with `b₀` the standard orthonormal basis; its domain has volume `1` by `ZSpan.fundamentalDomain_ae_parallelepiped` and `OrthonormalBasis.volume_parallelepiped`.
8. **`measurable_periodicRiesz`, written proof: minor.** I found no `Measurable.tsum` for complex series in Mathlib. Use the first route (continuous on the open set `Λᶜ`, `Λ` countable).
9. **`differentiable_periodicRiesz`, written proof: minor.** The derivative of the integrand has a factor `log t`. For `t ≥ 1` the margin `t^{R/2+1}` absorbs it; for `t ≤ 1` say that `|log t| ≤ 1/t` is absorbed by `e^{-π²r²/t}`. Take `1/Γ(s/2)` out of the integral first. The finitely many `v` with `|x+v| < 1` need their own bound in `differentiableOn_tsum_of_summable_norm`, which asks for a bound for every index.
10. **Sums over the dual lattice: minor.** Poisson in Tau Ceti is over the subtype `ZLattice.dual L`, the definitions use `dualLattice Λ`. State once in `Lattice.lean` the equivalence of the index types, or `∑' w : dualLattice Λ, f w = ∑' w : ZLattice.dual Λ, f w`; M02 and M03 both need it. Likewise export the lemma "`∑ nearTerm s r_i` is entire" from `Basic.lean` instead of repeating it in `Epstein.lean`.
11. **Trivial interface**: `secondOrderTerm_le_contEnergy` has `covolume * volume.real D = 1`, `proposition3` has the factors in the other order.

The other library lemmas that the three documents name exist, and the Tau Ceti files for lattices, Poisson and Gaussians are compiled.

## The Terras statement
* The Lean statement (`|v|² ≤ δd/(2πe)`) is true, and the written proof is correct. I checked the change of cut `1 → π`, the substitution `τ = eσ`, the bound `e^{-1/4}/(2√s)` for `s ≥ 1` (numerically for `s = 1, …, 500`), and that the threshold in `d` depends only on `δ`.
* The printed condition `m(Λ) ≤ δ√(d/(πe))`, i.e. `m² ≤ δ²d/(πe)`, is implied by ours for `δ ≤ 1/2`, since then `δ²/(πe) ≤ δ/(2πe)`. So the theorem covers the printed claim for `δ ≤ 1/2`. Optional corollary.
* The printed claim is false for `δ` near `1`. By Kabatiansky–Levenshtein every lattice with `|Λ| = 1` has `m² ≤ (0.8717 + o(1)) d/(πe)`. For `δ > 0.934` and `d` large all lattices satisfy the condition, so `ζ_Λ(δd) > 0` for all of them, against `∫ ζ_Λ(s) dλ_d(Λ) = 0` in Section 1.3.
* **Not verified**: what [13, Theorem 1] and [14, 4.4.4] say. I could not get either text. `NOTEBOOK.md` should not attribute our condition to Terras without a check.

## Candidates for NOTEBOOK.md
Page numbers are those of the PDF file (3 = first page of the article).
1. p. 8, Section 1.3: the residue of `ζ_Λ` at `d` is `ω_{d-1}/|Λ|`; the printed value needs `|Λ| = 1`. The same in "as the Epstein zeta functions", Remark 2, p. 15.
2. (new) p. 8: `∫ ζ_Λ(s) dλ_d(Λ) = 0` needs `d ≥ 2`. For `d = 1` the only lattice with `|Λ| = 1` is `ℤ`, and `ζ_ℤ(s) = 2ζ(s) < 0` on `(0, 1)`. The conclusion `C_{s,d} < 0` is still true.
3. p. 15, Remark 2: the condition on the shortest vector, see above.
4. pp. 4–5: `F_{s,Λ}` is undefined on `Λ` (the first integral diverges for `s > 0`), so the infimum over `(ℝ^d)^N` needs the convention `F = +∞` there. "`F_{s,Λ}(x)` is entire in `s`" needs `x ∉ Λ`.
5. p. 5 and p. 9: "all the sums in (1) converge uniformly". The second does, in `x`. The first does only on compact subsets of `ℝ^d ∖ Λ`, and the integration over `Ω` crosses the singularity: Tonelli is needed there, and `s < d`.
6. (new) p. 13, Section 2.1: "any bounded domain" is more than Proposition 2 gives (boundary of measure zero). True by the rearrangement inequality, finding 2.
7. p. 15: `m(Λ) = {…}` should be `min {…}`.
8. Simplification: the bound `ℰ(n) ≤ meanConst n² + (A_{s,d}|Λ|^{-s/d} + ε)n^{1+s/d}` holds without the asymptotic formula (2), by monotonicity of `ℰ(n)/(n(n-1))`. Correct, and a real improvement on the text.
