# Formalization of Marzo–Ortega-Cerdà, *Expected Riesz energy of some determinantal processes on flat tori* (2018)

A Lean 4 / Mathlib formalization of

> J. Marzo, J. Ortega-Cerdà, *Expected Riesz energy of some determinantal processes on flat tori*, Constr. Approx. 47 (2018), 75–88. MR3742810.

The formalization was directed by one of the authors (J. Ortega-Cerdà).

## What is proved

Let `Λ` be a lattice in `ℝ^d` with dual `Λ^*`, and `0 < s < d`. The periodic Riesz `s`-energy of `N` points of the torus `ℝ^d/Λ` is the sum over the pairs of the potential `F_{s,Λ}`, the analytic continuation of `∑_{v ∈ Λ} |x + v|^{-s}` plus a constant.

> **Theorem 1.** For the determinantal process with kernel `∑_{w ∈ κ} e^{2πi⟨u - v, w⟩}`, where `κ ⊂ Λ^*` has `t` elements, the expected energy is
> `2π^{d/2} / (Γ(s/2)(d-s)|Λ|) (t² - t) - π^{s-d/2} Γ((d-s)/2) / (Γ(s/2)|Λ|) ∑_{w ≠ w' ∈ κ} |w - w'|^{s-d}`.

If `κ` is the set of points of `Λ^*` in a large dilation of a domain, the second order term of the energy is a Riesz energy of the domain (Proposition 2). It is best for the ball, by Riesz's rearrangement inequality (Theorem 2), and then it is explicit (Proposition 3). This gives an upper bound for the minimal energy.

| Paper | Lean (namespace `PeriodicRiesz`) |
|---|---|
| Section 1.1: convergence of `ζ_Λ(s; x)` exactly for `s > d`; the dual lattice | `summable_norm_epsteinHurwitz`, `not_summable_norm_rpow`, `mem_dualLattice_latticeOf`, `covolume_latticeOf` |
| Formula (1): convergence, entire in `s`, relation with `ζ_Λ(s; x)` | `summable_norm_nearTerm`, `summable_norm_farTerm`, `differentiable_periodicRiesz`, `periodicRiesz_eq_epsteinHurwitz_add` |
| Section 1.2: `det(K(x_i, x_j))/N!` is a probability density of `N` different points, with the right joint intensities | `isProbabilityMeasure_dppMeasure`, `ae_injective_dppMeasure`, `lintegral_prod_card_dppMeasure` |
| **Proposition 1** | `proposition1`; for real functions, `proposition1_real` |
| Section 1.2.1: characters, kernels and trace | `integral_exp_mul_conj_exp_torusMeasure`, `laplacian_exp_add`, `isProjectionKernel_latticeKernel` |
| Section 1.2.2: Dirichlet kernels (corrected), eigenspaces | `latticeKernel_cubeFrequencies`, `mem_span_exp_iff`, `finrank_span_exp`, `card_sphereFrequencies_two_four` |
| Section 1.3: the Epstein zeta function; `ζ_Λ(0) = -1`; residue (corrected) | `epsteinZeta_eq_tsum`, `differentiableOn_epsteinZeta`, `epsteinZeta_zero`, `tendsto_sub_mul_epsteinZeta` |
| **Formula (2)**, quoted from Hardin, Saff, Simanek and Su: the second order term of the minimal energy, with the same constant `C_{s,d}` for all lattices | `hasSecondOrderTerm`, `HasSecondOrderTerm.eq_secondOrderConst` |
| Section 1.3: `C_{s,d} ≤ ζ_Λ(s)`, `C_{s,d} < 0` | `secondOrderTerm_le_epsteinZeta`, `secondOrderTerm_neg` |
| Section 2: the first formulas and (3) | `integral_energy_dppMeasure`, `integral_integral_periodicRiesz_sub`, `integral_energy_dppMeasure_eq_sub` |
| **Theorem 1** | `theorem1` |
| Remark 1: independent points; two frequencies | `integral_energy_uniform`, `integral_energy_dppMeasure_le_uniform`, `sum_pair_maximal_iff` |
| **Proposition 2** | `proposition2` |
| **Theorem 2** (Riesz's rearrangement inequality) and the optimal domain | `theorem2`, `contEnergy_le_ball` |
| Section 2.1: `C_{s,d}` and the energy of a domain | `secondOrderTerm_le_contEnergy`, `secondOrderTerm_le_constA` |
| Section 2.1 without the constant `C_{s,d}` (new) | `minEnergy_le_constA` |
| **Proposition 3** and the integral of `J_{d/2}(t)² t^{-1-s}` | `proposition3`, `integral_realBesselJ_sq`, `integral_realBesselJ_sq_eq_hypergeometric` |
| Remark 2: `A_{0,d} = -1`, residue, sign | `constA_zero`, `tendsto_sub_mul_constA`, `constA_neg` |
| Remark 2: `ζ_Λ(δd) > 0` for lattices with a short vector (corrected) | `epsteinZeta_pos_of_short_vector` |

**No hypothesis from the literature.** The results that the paper quotes are proved, among them the asymptotic formula (2), a theorem of Hardin, Saff, Simanek and Su (Int. Math. Res. Not. 2017), Riesz's rearrangement inequality, the joint intensities, the integral of the Bessel function and `C_{s,d} ≤ ζ_Λ(s)`.
The proof of (2) is not the one of the source: the limit exists for each lattice by periodic repetition of a configuration, it is the same for commensurable lattices, and it is stable under linear maps near an isometry; see [`blueprint/M09_SecondOrder.md`](blueprint/M09_SecondOrder.md). `secondOrderConst d s` is the constant `C_{s,d}`, defined as the limit for `ℤ^d`.

Not formalized, because the paper only mentions them: the conjectured values of `C_{s,d}` for `d = 2, 4, 8, 24` and Figure 1, `C_{s,1} = 2ζ(s)`, the minimum of `ζ_Λ(s)` for `d = 2`, Siegel's integration formula, the zeros of the zeta functions of the known lattices, and the logarithmic energy.

## What the formalization found

The theorems are correct, with the printed constants. [`NOTEBOOK.md`](NOTEBOOK.md) lists the points that need a correction or a precision; the main ones:

- **Remark 2** (15): the condition on the shortest vector cannot be right for `δ` near `1`; it is proved with `m(Λ)² ≤ δd/(2πe)` and `|Λ| = 1`.
- **Proof of Proposition 2** (9–11): an exponent, a missing linear map, and the bound of the sum near the diagonal.
- **Proposition 1** (4) is stated for positive functions and used for one that changes sign.
- **The Dirichlet kernel** (5) and **the residue of the Epstein zeta function** (6) have the wrong normalization.
- **A shorter proof of the asymptotic formula (2)**, without potential theory (`hasSecondOrderTerm`).
- A simplification: the bound for the minimal energy does not need the asymptotic formula (2), because `ℰ(N)/(N(N-1))` does not decrease.

A corrected version of the paper is [`fixed/periodic_riesz_fixed.pdf`](fixed/periodic_riesz_fixed.pdf).

## Status

**No `sorry`, no hypothesis from the literature.** The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. 63 theorems are accepted by [comparator](https://github.com/leanprover/comparator) against the self-contained file
[`PeriodicRieszChallenge.lean`](PeriodicRieszChallenge.lean) (see [`comparator/README.md`](comparator/README.md)). The library `PeriodicRiesz` (10147 lines, 27 files) builds without warnings with the Mathlib standard linter set; see [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893` (determinantal ensembles, Poisson summation for lattices, Steiner symmetrization, Schwarz rearrangement, Bessel and hypergeometric functions), and the library `AnalysisToolkit` `v0.3.0` ([`joaquimortega/AnalysisToolkit`](https://github.com/joaquimortega/AnalysisToolkit), which fixes the versions of the other two).

```sh
lake exe cache get
lake build PeriodicRiesz
```

## Repository

| Path | Content |
|---|---|
| `PeriodicRiesz/` | the formalization: `Defs.lean`; `Dpp/` (determinantal processes), `Potential/` (lattices, `F_{s,Λ}`, Epstein zeta function), `Energy/` (Theorem 1, Proposition 2, examples), `Rearrangement/` (Theorem 2), `Special/` (Proposition 3), `UpperBound.lean` (Section 2.1, Remark 2) |
| `PeriodicRieszChallenge.lean`, `PeriodicRieszSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | one detailed proof document per module, guides, quality pass |
| `reviews/` | independent reviews of the statements and proofs before the implementation |
| `NOTEBOOK.md` | errors, gaps, choices and simplifications |
| `fixed/` | the corrected paper (the TeX and the version with changes in red are kept locally) |

Made with Claude Code: design by Claude Opus 5.6, independent reviews by agents, implementation by Claude Sonnet 5.6. License: Apache-2.0.
