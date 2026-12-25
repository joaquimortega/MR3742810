# Notebook: J. Marzo, J. Ortega-Cerdà, *Expected Riesz energy of some determinantal processes on flat tori*

Pages are those of the printed version (Constr. Approx. 47 (2018), 75–88), which is the authoritative source. The main results (Theorem 1, Propositions 2 and 3, and the bound for `C_{s,d}`) are correct, with the same constants. The names in parentheses are those of the Lean declarations.

## 1. Mistakes, gaps and points that need a precision

1. **Page 77, `F_{s,Λ}` on the lattice.** Formula (1) defines `F_{s,Λ}(x)` for `x ∉ Λ`, but the minimal energy is an infimum over all `(ℝ^d)^N`. For `s > 0` the first integral diverges at `x ∈ Λ`, and `F_{s,Λ}(x) → +∞` there (`tendsto_periodicRiesz_nhdsWithin`), so the value is `+∞`.
   In Lean the infimum is over the configurations whose points are different modulo `Λ`.
2. **Pages 77 and 81, "all the sums in (1) converge uniformly".** The second sum does. The first one does, for `x` bounded, only after removing the finitely many terms with `x + v` near `0`, which are unbounded like `|x + v|^{-s}`. For the interchange of sum and integral in the proof of Theorem 1 one needs Tonelli's theorem, and there `s < d` is used (`integrable_periodicRiesz`).
3. **Page 78, Definition 1.** The trace and the joint intensities use the values `K(x, x)`, but an integral operator determines `K` only almost everywhere. One must fix the kernel at every point, `K(x, y) = ∑_i φ_i(x) conj φ_i(y)`. In Lean the identities of a projection kernel hold at every point (`IsProjectionKernel`), and this formula is a theorem (`exists_orthonormal`).
4. **Pages 79 and 80, Proposition 1** is for `f ≥ 0`, and it is used for `F_{s,Λ}(x - y)`, which changes sign (for `Λ = 4ℤ`, `s = 1/2`, `F(2) ≈ -0.116`). It is enough that the function under the integral is integrable (`proposition1_real`), which is true for `0 < s < d`.
5. **Page 79, the Dirichlet kernel.** With the characters `e^{2πi⟨u, λ⟩}` it is `D_N(x) = sin((2N+1)πx)/sin(πx)`; the printed one is for the period `2π` (`latticeKernel_cubeFrequencies`).
6. **Page 80, the residue of `ζ_Λ` at `d`** is `ω_{d-1}/|Λ|`; the printed value is for `|Λ| = 1` (`tendsto_sub_mul_epsteinZeta`).
7. **Page 80, `∫ ζ_Λ(s) dλ_d(Λ) = 0`** needs `d ≥ 2`. For `d = 1` the only lattice with `|Λ| = 1` is `ℤ`, and `ζ_ℤ(s) = 2ζ(s) < 0` for `0 < s < 1`. The conclusion `C_{s,d} < 0` holds for all `d`; it also follows from the bound of Section 2.1 (`secondOrderTerm_neg`).
8. **Page 81, Remark 1.** For a fixed `Λ` the length `m(Λ^*)` gives the density of the sphere packing with centres at `Λ^*`, not the one of the densest lattice packing. For the latter one has to vary the lattice too.
9. **Page 83, proof of Proposition 2.** The error `o(t_N^{1+d/s})` must be `o(t_N^{1+s/d})`.
10. **Page 84, the truncated kernel.** The arguments must be `(A^t)^{-1}N^{-1/d}z` and `(A^t)^{-1}N^{-1/d}z'`; as printed, the limit is right only for `A = I`.
11. **Page 84, the sum near the diagonal.** (a) For `z, z' ∈ ℤ^d` the condition is `|z - z'| ≥ 2√d` and the cubes have side `1`; the printed text mixes the scales of `ℤ^d` and of `N^{-1/d}ℤ^d`. (b) "`½|z - z''| ≤ |z - z''|`" must be "`½|z - z'| ≤ |z - z''|`".
    (c) The sum is not bounded by the integral over `{|x - y| ≤ ε} ∩ 𝒟 × 𝒟`: the cubes of the points near `∂𝒟` leave `𝒟`, and the distances can double. It is bounded by `(t_N/N) ∫_{|y| ≤ 2ε} |y|^{s-d} dy`, up to a constant (`exists_sum_norm_rpow_le`).
12. **Page 85, Theorem 2.** The functions `f` and `g` must be measurable, and `H` is a function on `[0, ∞)`. The rearrangement is usually defined if the sets `{f > t}`, `t > 0`, have finite measure; with the definition used in Lean (`rearrangement`) this is not necessary. Also "the unit ball `𝕊^{d-1}`" must be "the unit sphere".
13. **Page 85, Section 2.1.** The process has `t_N` points, not `N`; one compares with (2) along the sequence `t_N`. "Any bounded domain" is more than Proposition 2 gives, because the boundary can have positive measure. The bound is true for every bounded measurable `𝒟`, by the case of the ball and Theorem 2 (`secondOrderTerm_le_contEnergy`).
14. **Page 86, Proposition 3.** It is for `0 < s < d`. In the proof `K` must be bounded and measurable, and `(f_s ∗ χ_K, χ_K) = (f̂_s χ̂_K, χ̂_K)` needs a justification, because `χ_K` is not a Schwartz function (`integral_norm_sub_rpow_eq_fourier`, item 2.4). It is used with `d - s` in the place of `s`, which is not said.
15. **Page 87, Remark 2, the condition on the shortest vector.** The printed statement is: for `0 < δ < 1` and `d` large, `ζ_Λ(δd) > 0` if `m(Λ) ≤ δ √(d/(πe))`. It lacks the normalization `|Λ| = 1`, and it is false for `δ` near `1`: by the Kabatiansky–Levenshtein bound all the lattices with `|Λ| = 1` have `m(Λ)² ≤ (0.872 + o(1)) d/(πe)`,
    so for `δ > 0.934` and `d` large we would have `ζ_Λ(δd) > 0` for all of them, against `∫ ζ_Λ dλ_d = 0`. We prove it with the condition `m(Λ)² ≤ δd/(2πe)` (`epsteinZeta_pos_of_short_vector`), which contains the printed one for `δ ≤ 1/2`.
    We could not consult the sources quoted there ([13] and [14] of the paper), so we do not know if the misprint is in the paper or comes from them. (Not used in the results. The argument with the Kabatiansky–Levenshtein bound is not formalized.)
16. **Misprints.** Page 87: `m(Λ)` is the *minimum* of the set. Reference [1]: the author is K. Alishahi.

## 2. What is proved in another way, and why

1. **Proposition 1** and the fact that the density `det(K(x_i, x_j))/N!` has the right marginals are quoted from [4] and [2]. They are proved (`lintegral_prod_card_dppMeasure`, `proposition1`) with the determinantal ensembles of Tau Ceti. The process is given by the law of the random vector; the theorem of Macchi and Soshnikov is not needed.
2. **Proposition 2.** The sum near the diagonal is estimated with one bound, `∑_{0 < |w| ≤ R} |w|^{-t} ≤ C R^{d-t}`; then the splitting of the paper at `2√d` is only a step in the proof of this bound. The lattice is not reduced to `ℤ^d`.
3. **Theorem 2** (Riesz's rearrangement inequality) is quoted from [10]. We prove it with Steiner symmetrizations, whose convergence to a ball is in Tau Ceti. For the one dimensional case we use an argument which is not the one of [10]: for `ψ(y) = |A ∩ (y-c, y+c)|` and the corresponding function `ψ^*` of the centred interval, the difference of the distribution functions
   `|{ψ > t}| - |{ψ^* > t}|` changes sign only once, from `+` to `-`, because `ψ` is `1`-Lipschitz, and the integrals of `ψ` and `ψ^*` are equal (`riesz_interval`).
4. **The formula for `∫_{K×K} |x - y|^{-s}`** with the Fourier transform: `|x|^{-s}` is a superposition of Gaussian functions, and all the functions are positive, so Tonelli's theorem replaces the distributions.
5. **The integral of `J_{d/2}(t)² t^{-1-s}`** is taken from tables in the paper, with a value of `₂F₁` at `1`. We prove it (`integral_realBesselJ_sq`) with Neumann's formula `J_{d/2}(t)² = (2/π) ∫_0^{π/2} J_d(2t cos θ) dθ` and the integral of `J_d(t) t^{-1-s}`. The form with `₂F₁` is also proved, with Gauss's theorem.
6. **`C_{s,d} ≤ ζ_Λ(s)`** is quoted from [9]. It is proved with the energy of the points of `m⁻¹Λ` (`secondOrderTerm_le_epsteinZeta`).

7. **The asymptotic formula (2)** is quoted from [9] (Hardin, Saff, Simanek, Su). It is proved (`hasSecondOrderTerm`, 25 December 2026) with an argument that is not the one of [9]; the text of [9] was not used. The full proof is in `blueprint/M09_SecondOrder.md`. In short:
   (a) if `Λ' ⊂ Λ` has index `N`, a configuration of `n` points for `Λ` gives one of `nN` points for `Λ'`, with energy `N E_Λ(ω) + O(n)` (`minEnergy_tiling`). For `Λ ⊂ m⁻¹Λ` this and the monotonicity of `ℰ(n)/(n(n-1))` give the limit for each lattice; in general, the constant is the same for a lattice and a sublattice;
   (b) formula (1) divides the energy into a short range part and a long range part, both nonnegative and with functions that decrease with the lengths (in `Λ` and in `Λ^*`). So a linear map near an isometry changes the energy per point by little, uniformly in the number of points (`exists_energy_map_le`), and the constant is continuous in the lattice;
   (c) the lattices with a multiple in `ℤ^d` are dense.
   The constant `C_{s,d}` is defined as the limit for `ℤ^d` (`secondOrderConst`). The conditional theorems of the first version are now `HasSecondOrderTerm.le_constA`, `.le_contEnergy`, `.le_epsteinZeta` and `.neg`.

## 3. Simplifications

1. **The bound of Section 2.1 does not need the asymptotic formula (2).** As `ℰ(N)/(N(N-1))` does not decrease (`minEnergy_div_mono`), the bound for the sequence `t_N` gives it for all `N`:
   `ℰ_{s,Λ}(N) ≤ 2π^{d/2}|Λ|⁻¹/(Γ(s/2)(d-s)) N² + (A_{s,d}|Λ|^{-s/d} + ε) N^{1+s/d}` for every `ε > 0` and `N` large (`minEnergy_le_constA`).
2. **The value of the integral** in Proposition 3 is, more simply, `Γ((d-s)/2) Γ((s+1)/2) / (2√π Γ(s/2+1) Γ((d+s)/2+1))`, by the duplication formula.
3. **The positivity of `ζ_Λ(δd)` in Remark 2** needs only one consequence of Poisson's formula, `∑_{v ∈ Λ} e^{-t|v|²} ≥ (π/t)^{d/2}` for `|Λ| = 1` (`rpow_le_tsum_gaussian`), and the term of the short vector.
4. **The Fourier coefficients of `F_{s,Λ}`** (proof of Theorem 1). The unfolding is applied to the whole first sum of (1), so Fubini's theorem is used only on `ℝ^d × (1, ∞)`.
