# rv1 — M01 (determinantal processes), M04 (expected energy), M05 (Proposition 2)

Read: PDF pp. 3–16 (pages of the offprint file), `Defs.lean`, `Dpp/*`, `Energy/*`, M01, M04, M05; M02 and `Potential/*` as interface only.
Checks: `scratch/rv1_num.py`, `scratch/rv1_a.lean`, `rv1_b.lean`, `rv1_c.lean`.

## Verdicts
| Module | Statements | Written proofs |
|---|---|---|
| M01 | accept, all true and faithful | accept with small repairs (4, 5) |
| M04 `Expected` | accept, all true and faithful | accept after finding 1 |
| M04 `Examples` | accept, all true | accept after finding 2 |
| M05 | accept, all true and faithful | accept with small repairs (3, 6) |

No blocker. No false statement found. Two majors (1, 2), both about proofs or interfaces, not about existing statements.

## What was checked
**By hand, in Lean conventions**
- `n = 0`, `κ = ∅`: `Measure.pi` over `Fin 0` is a Dirac mass, the empty determinant is 1, so `dppMeasure` is a probability; both sides of (3) and Theorem 1 are 0.
- `lintegral_prod_card_dppMeasure`: `k = 0` gives 1 = 1; `k > n` gives 0 = 0 (determinant of rank `≤ n`).
- `exists_orthonormal` for a `μ` that is not σ-finite: true, the proof has no Fubini. `n = 0` forces `K = 0` everywhere.
- `proposition1_real` has no measurability hypothesis on `f`: still true. `ρ₂ f` is a.e. measurable, so `f` is a.e. measurable on `{ρ₂ ≠ 0}`, and the law of `(x_i, x_j)` is absolutely continuous with respect to `μ⊗μ` on that set.
- Junk value of `F` on `Λ`: harmless; `{(u,v) : u - v ∈ Λ}` is null for `μ⊗μ`, and `F` is periodic everywhere, also with the junk value.
- `d = 0`: excluded by `0 < s < d` or `hd`; `tendsto_card_div` is really false for `d = 0`, so `hd` is needed. `mem_span_exp_iff` and `integrableOn_norm_sub_rpow` are true for `d = 0`.
- `N = 0` in the limits and `t_N = 0` for small `N`: irrelevant (`atTop`).
- `sum_pair_maximal_iff`: `s ≤ 0` is allowed and true.
- `contEnergy (dualMeasure Λ) D t = |Λ|² ∫∫_{D×D}`, equal to `(covolume Λ^*)⁻² ∫∫`: M05 and `Defs` agree.
- Exponents: `S = N^{2-(d-s)/d} S_N = N^{1+s/d} S_N`; the near-diagonal bound is `ε^{d-t}` as written.

**In Lean**
- The printed forms of `theorem1`, `proposition2`, `tendsto_sum_sum_norm_rpow`, `sum_pair_maximal_iff`, `mem_span_exp_iff` have the right casts (`↑d - s`, `s / ↑d`, `1 / ↑d` in `ℝ`).
- Proved: the bridge `dppMeasure μ (finiteRankKernel φ) n = determinantalEnsemble μ φ`.
- Proved: the integral identity of `proposition1_real` for `finiteRankKernel φ`, with the sum over `Fin 2 ↪ Fin n`, from the lemmas named in M01.
- Not proved: the reindexing of that sum as `∑ i, ∑ j with j ≠ i`. I tried it, did not finish the subtype bookkeeping, and removed the attempt.
- `card_sphereFrequencies_two_four`: `rfl` and `decide +kernel` both work.

**Numerically**
- Skew lattice in `ℝ²`, `s = 0.7`, `κ` with 3 points: `∫F dμ = 1.8252388618` (formula: same to 12 digits); `∫|K|²F dμ = 7.39437160` (formula of Theorem 1: `7.39437157`).
- Limit (5), same lattice, `D` a square: `S_N = 4.248, 4.668, 4.854` for `N = 400, 1600, 6400`, against `I_ν^D = 5.12`. Convergence is slow, compatible with an error of order `N^{-s/d}`; this is a consistency check only.
- Dirichlet kernel, `N = 3`, `x = 0.23`: sum `-1.42275`, Lean formula `-1.42275`, printed formula `6.28193`.

## Findings
1. **`integrable_energy_dppMeasure` (M04 steps 2, 3, 5) — major, interface.** `integrable_prod_iff'` needs that `u ↦ F(u - v)` is integrable on `Ω` for a.e. `v`. No frozen statement gives it: `integral_torusMeasure_add_right` is an equality of Bochner integrals and says nothing about integrability. That lemma is also only for `ℂ`-valued functions, while M04 applies it to `|f|` and `f`.
   Fix, in `Potential/Lattice.lean`: state `integral_torusMeasure_add_right` for `f : Euc d → E`, `[NormedAddCommGroup E] [NormedSpace ℝ E]`, and add
   `theorem integrable_torusMeasure_add_right {f : Euc d → E} (hf : ∀ v ∈ latticeOf b, ∀ x, f (x + v) = f x) (hi : Integrable f (torusMeasure b)) (a : Euc d) : Integrable (fun u ↦ f (u + a)) (torusMeasure b)`.
   Proof: `MeasureTheory.IsAddFundamentalDomain.integrableOn_iff` for `Ω` and `Ω + a` (translate: additive version of `IsFundamentalDomain.smul_of_comm`).
2. **`mem_span_exp_iff`, step 2 of `←` (M04) — major, proof.** "Descend to `UnitAddTorus` as in `TauCeti/Analysis/Fourier/Poisson/Lattice.lean`" cannot be followed: `toTorus`, `isQuotientMap_toTorus`, `mFourier_toTorus`, `coords`, `mFourierCoeff_periodization_eq_setIntegral` are all `private` there. The text also does not say why `mFourierCoeff` equals `c_n`, an integral for `torusMeasure`.
   Fix: use the public API of `TauCeti/Analysis/Fourier/Torus/Projection.lean`: `TauCeti.UnitAddTorus.proj`, `proj_eq_proj_iff`, `proj_surjective`, `mFourier_proj`, `UnitAddTorus.measurePreserving_toEuclideanSpaceIoc`; continuity of the descended function from `TauCeti.UnitAddTorus.isOpenQuotientMap_coe`; `mFourierCoeff_eq_integral_volume` (`TauCeti/MeasureTheory/Measure/Haar/UnitAddTorus.lean`). Then `[0,1]^d` and `ZSpan.fundamentalDomain (stdBasis d)` differ by a null set and `volume Ω = 1`.
3. **M05, first paragraph — minor.** `IsZLattice.isAddFundamentalDomain` does not exist. The name is `ZLattice.isAddFundamentalDomain (b : Basis ι ℤ L) μ`, with domain `ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)`; `ZSpan.floor` then has values in `span ℤ (range (b.ofZLatticeBasis ℝ L))`, which is `L` by `Basis.ofZLatticeBasis_span`.
4. **M01, `exists_orthonormal` step 3 — minor.** `Submodule.exists_finrank_eq…` is not a usable name. Use `exists_finset_linearIndependent_of_le_rank` in `H`, then `InnerProductSpace.gramSchmidtNormed_orthonormal`.
5. **M01, `exists_orthonormal` — minor, wording.** `H` is first the span of the `k x`, then of the `k' y`. Only the second is right for step 1. Define `H` once, with `k' x` = class of `K(·,x)`.
6. **M05, `r_h` — minor.** I found no library lemma for the measurability of `ZSpan.floor`. Say how: countably many values, and the preimage of `hw` is `h(w + P)`; or skip `r_h` and write the integral as a finite sum over the cells.
7. **Useful lemmas not named — minor.** `TauCeti.integrableOn_norm_rpow_ball`, `TauCeti.integral_norm_rpow_ball`, `TauCeti.integrableOn_norm_sub_rpow_ball` (`TauCeti/MeasureTheory/Integral/NormRpow.lean`) give the radial integrals of M05 items 3, 4, 5 directly.
   `ZLattice.abs_tsum_sub_integral_div_covolume_le` (`TauCeti/Algebra/Module/ZLattice/RiemannSum.lean`) is only for Lipschitz functions of compact support, so it does not replace items 1 and 2.
8. **`intVec` (Examples) — minor, duplicate.** It is `TauCeti.latticePoint` by definition. Keep it if the comparator needs it, but add `intVec n = TauCeti.latticePoint n := rfl` to use the API of finding 2.
9. **Coverage — minor, optional additions.**
   - The first display of Section 2, `𝔼E = ∫∫(K(u,u)K(v,v) - |K(u,v)|²)F(u-v)`, exists only inside a proof. It is worth a lemma.
   - "The eigenspace has dimension `r_d(N)`" is given only through `mem_span_exp_iff` and `linearIndependent_exp`; add `finrank = (sphereFrequencies d N).card`. The docstring of `linearIndependent_exp` now claims this and the statement does not say it.
   - Remark 1, "the improvement comes from the last summand": the inequality `𝔼_det ≤ 𝔼_uniform` is a one-line corollary of `theorem1` and `integral_energy_uniform`.
10. **Docstring of `integrableOn_norm_sub_rpow` — minor.** It says `0 ≤ t < d`; the statement has only `t < d` (true).

## Coverage of the PDF
- Section 1.2: probability law, simple with `n` points, joint intensities, Definition 1, Proposition 1: covered. The kernel identities are required at every point, not a.e.; this is stronger than Definition 1, needed for the density on the diagonal, and explained in the docstring.
- 1.2.1: covered, in `Potential/Lattice.lean`. 1.2.2: covered, except the dimension (9).
- (3), Theorem 1, Remark 1 (uniform points, two points), Definition 2, Proposition 2, (5): covered.
- Not stated: "equivalently, the density of the densest lattice sphere packing" (see P7).

## Mistakes and imprecisions of the paper, for NOTEBOOK.md
Page = page of the offprint file, as read.
- **P1, p. 7, Dirichlet kernel.** With characters `e^{2πi⟨u-v,λ⟩}` it must be `D_N(x) = sin((2N+1)πx)/sin(πx)`. The printed one has period `2π`. Error.
- **P2, p. 8, first display of Section 2.** Proposition 1 is for `f ≥ 0`, but `F` changes sign. Example: `d = 1`, `Λ = 4ℤ`, `s = 1/2`: `F(2) = -0.1160`. Fix: `F` is integrable on the torus for `0 < s < d` (or bounded below). Gap.
- **P3, p. 9, proof of Theorem 1.** "Observe that the sums converge uniformly" is false on `Ω` for the first sum: its terms with `u + v` near 0 are unbounded, like `|u+v|^{-s}`. The interchange needs Tonelli and `s < d`. Gap.
- **P4, p. 11, proof of Proposition 2.** `o(t_N^{1+d/s})` must be `o(t_N^{1+s/d})`. Misprint; as printed it is too weak.
- **P5, p. 12, truncated limit.** The sum over `z, z' ∈ N^{1/d}A^tD` of `f_ε(N^{-1/d}z, N^{-1/d}z')` tends to `∫_{A^tD×A^tD} f_ε dxdy`, not to `∫_{D×D} f_ε dν dν`, unless `A = I`. The factor `(A^t)^{-1}` is missing in the arguments. Also, the sum omits `z = z'`; the diagonal contributes at most `ε^{s-d} t_N/N² → 0`. Slip.
- **P6, p. 12, near-diagonal bound.** (a) `z, z' ∈ ℤ^d` with `|z - z'| ≥ 2√d/N^{1/d}` mixes two scales: the points must be in `N^{-1/d}ℤ^d`. (b) `½|z - z''| ≤ |z - z''|` must be `½|z - z'| ≤ |z - z''|`. (c) The bound by the integral over `{|x-y| ≤ ε} ∩ D×D` is not justified: cells of points near `∂D` leave `D`, and distances can grow by a factor. Use a full-space ball of larger radius, as in `exists_sum_norm_rpow_le`. (a), (b) misprints; (c) gap.
- **P7, p. 9, Remark 1.** For a fixed `Λ`, `m(Λ^*)` gives the packing density of the lattice `Λ^*`, not of the densest lattice; for that one must also vary `Λ` with fixed covolume. Imprecision.
- **P8, small points.** p. 5: `Ω` is called compact but is half-open. pp. 8–11: `𝔼_{ω∈(ℝ^d)^{t_N}}` should be over `Ω^{t_N}`. p. 5: `inf` over all of `(ℝ^d)^N` needs `F = +∞` on `Λ`, which (1) defines only off `Λ`.

Simplification: the splitting `≤ 2√d` / `> 2√d` of the paper is not needed separately once `∑_{0<|w|≤R}|w|^{-t} ≤ C R^{d-t}` is proved for all `R` (M05 item 4).
