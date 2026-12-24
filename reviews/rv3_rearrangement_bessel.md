# rv3: M06 (rearrangement), M07 (Bessel), and the definitions that they use

**Verdict M06: accepted, no blocker, no major.** All statements true as written, including the new `rearrangement`; the proof of `riesz_interval` is correct.
**Verdict M07: accepted, no blocker, no major.** All statements true as written; the Neumann + Weber computation is correct.
**Defs (contEnergy, dualMeasure, rearrangement, sphereArea, realBesselJ, fourierConst, constA): accepted.**
Theorem 2, the discussion after it and Proposition 3 are covered. The findings below are minor: superfluous hypotheses, small omissions in the written proofs, and lemmas of Tau Ceti that shorten the work.

## 1. What was checked
*By hand:* every step of both blueprints, all exponents and constants, and the statements at `d = 0`, `d = 1`, `r ≤ 0`, `c ≤ 0`, null sets, infinite measures, the diagonal.
*Numerically:*
* `scratch/rv3_riesz.py`, exact rational arithmetic, 1500 random pairs of unions of at most 5 intervals, random `c`: 0 violations of the inequality, of `ψ ≤ T`, of `∫m = 2ca`, of "`m - m*` nonincreasing on `(0, sup ψ)`", of the single crossing (sign + then −), and of the Lipschitz property. The monotonicity and the crossing are tested at the values of `ψ` at its nodes and at 39 more levels.
* `scratch/rv3_bessel.py` (mpmath): Neumann's formula, `n = 0..4`; the coefficient identity, `n ≤ 4`, `k ≤ 3`; (i); Weber's integral, the printed Gamma value and the printed `₂F₁` form for `d = 1, 2, 3` (errors ≤ 1e-8, from truncating the oscillatory integral); Proposition 3 with the exact energy of the ball for `d = 1, 2, 3` and `|Λ| = 1, 2.5` (error 1e-20); the transform of the ball for `d = 1, 2, 3`, and the radial integral with `J_{-1/2}` for `d = 1`.
*In Lean:* `scratch/rv3_b.lean`, `scratch/rv3_c.lean` (they compile; rv3_c uses `theorem2`, still `sorry`). The coercions in the statements are real: `(d:ℝ) - s`, `Γ((d:ℝ)+1)`; `2^(d+1)` is a natural power. The two central theorems of Tau Ceti (`fourier_radial`, convergence of Steiner symmetrizations) use only the three standard axioms.

*Junk values.*
* `0^{-t} = 0` in `contEnergy` and in `integral_norm_sub_rpow_eq_fourier` is only on the diagonal; `/‖ξ‖^{d-s}` only at `ξ = 0`: null sets, because `0 < s < d` forces `d ≥ 1`.
* `d = 0`: `sphereArea 0 = 0`, and `volume_ball_rearrangement` is false for `d = 0` (`0^{1/0} = 1`), so its `hd` is needed. The other statements are vacuous or true.
* `d = 1`: `fourier_radial` is stated for all `n` and all `ξ ≠ 0`; `J_{-1/2}` has no pole of `Γ` in the denominator, and the integrand `ρ^{1/2}J_{-1/2}(aρ)` is bounded.
* Infinite measures: `eball 0 (∞/2) = univ`, so `riesz_interval`, `interaction_le_steinerSymmetrization` and `theorem2` are true for sets of infinite measure. `f = ∞`, `H(0) = ∞` and `0·∞ = 0` do no harm in `theorem2`.
* `₂F₁` at `1` is on the circle of convergence: `ordinaryHypergeometric` is a `tsum`, summable because `c-a-b = (s+1)/2 > 0`.

*The new `rearrangement`:* the definition is literally the one of Tau Ceti; `rearrangement_eq_schwarzRearrangement` is proved and compiles. It is the `f^*` of Lieb–Loss (open balls), extended to `f` with level sets of infinite measure. The docstring is right, also for infinite level sets.

## 2. Findings, M06
1. **`rearrangement_indicator_one`, minor.** `hd` and `hD` are not needed. Complete proof without them in `scratch/rv3_b.lean` (no `sorry`). Fix: delete both and paste the proof.
2. **`contEnergy_le_ball`, minor.** `hDb : IsBounded D` is not needed: `|D| < ∞` follows from `hr`, and the finiteness of the right side gives that of the left. `scratch/rv3_c.lean` derives the inequality of `lintegral`s from `theorem2` without it. Fix: delete `hDb`; docstring "Among the sets of a given finite measure".
3. **`interaction_le_steinerSymmetrization`, proof, minor.** "`|x-y| < r` iff `|σ-τ| < c`, `c = √(r²-|x'-y'|²)`" is false for `r < 0` (`√(r²-…) > 0`, the ball is empty). Fix: first the case `r ≤ 0`, where both sides are `0`. For `r > 0` and `|x'-y'| ≥ r` the junk value `√(negative) = 0` gives `ball σ 0 = ∅`, as wanted.
4. **`theorem2`, proof, minor.** `lintegral_eq_lintegral_meas_lt` is for real functions; here the values are in `ℝ≥0∞`. Use the module `TauCeti.MeasureTheory.Integral.LayerCake` (built): `lintegral_mul_eq_lintegral_lintegral_measure_inter`, as in Tau Ceti's own proof of the Hardy–Littlewood inequality, or `lintegral_mul_eq_lintegral_setLIntegral_ofReal_le`.
5. **`theorem2`, proof, minor.** The case `d = 0` is missing: "an open or closed ball is an open ball up to a null set" fails there (`{0}` has measure 1). `C_u` is `∅` or the point, which is `ball 0 1`; or prove `f^* = f` for `d = 0`. Also, when `C_u` is everything no limit is needed: both sides are `|A||B|`.
6. **`riesz_ball`, proof, minor.** The theorem of Tau Ceti gives *some* `r` with `|B(0,r)| = |A|`. Say that then `ball 0 r = ball 0 rA` (for `d ≥ 1`: equal radii, or both empty). `[Nontrivial (Euc d)]` needs `d ≥ 1`.
7. **`riesz_interval`, simplification of step 5.** `t₁` and the signed differences can be avoided, and everything stays in `ℝ≥0∞`. Let `t₀ = sup({0} ∪ {t : m*(t) < m(t)})`. By step 3, `m ≥ m*` on `(0,t₀)`, and `m ≤ m*` on `(t₀,∞)`. If `m*(t₀) ≥ β`, then `min(β,m*) = β` on `(0,t₀)`, so `min(β,m) ≤ min(β,m*)` off `t₀`.
   If `m*(t₀) < β`, then `(m*-β)⁺ ≤ (m-β)⁺` off `t₀` (on `(t₀,∞)` the left side is `0`); as `min(β,m) + (m-β)⁺ = m`, and the same for `m*`, `∫m = ∫m* < ∞` gives the claim.
   With the text as it is, say that `t₁ ∈ [0,∞]` (`t₁ = ∞` for `β = 0`) and treat `a = 0` apart.
8. **`contEnergy_le_ball`, proof, minor.** The finiteness for the ball is `integrableOn_norm_sub_rpow` of `Energy/RiemannSum`, which imports only `Potential/Lattice`: importing it makes no cycle and avoids a second proof.

## 3. Findings, M07
9. **`fourier_indicator_ball`, minor.** `hd` is superfluous: `ξ ≠ 0` implies `d ≥ 1`. Fix: delete it.
10. **`realBesselJ_half_sq`, proof, simplification.** The Cauchy product with Chu–Vandermonde for real arguments is in Tau Ceti: `Complex.hasSum_regularizedHGFun_zero_singleton_mul` (`RegularizedHypergeometric/Basic.lean`, built). With `a = b = ν+1`, `z = -(t/2)²` and `J_ν(t) = (t/2)^ν 𝐅(;ν+1;-(t/2)²)` it gives the coefficient `(2ν+k+1)_k/(k! Γ(ν+k+1)²)`, the one of the blueprint. `Ring.add_choose_eq` would need the translation of `Ring.choose` to Gamma functions.
11. **`∫_0^{π/2}cos^s`, minor.** The name `integral_cos_rpow` does not exist. Tau Ceti has `integral_sin_cpow_mul_cos_cpow` (`Analysis/SpecialFunctions/Beta/Trigonometric.lean`; `a = 1/2`, `2b-1 = s`), but this module is **not built** in the store: build it (`scripts/build_tauceti_module`) before launching the implementer, or say to use `Complex.betaIntegral`. The same lemma gives `∫cos^m` for Neumann's formula.
12. **Duplicate, minor.** `integral_exp_neg_sq_div_mul_rpow` (M02) is used in `integral_realBesselJ_mul_rpow` and in `integral_norm_sub_rpow_eq_fourier`. Import `Potential/Fourier` in both files (no cycle), or move the lemma to a small file; correct the column "Depends on" of `README.md`. Do not repeat the substitution.
13. **`fourier_indicator_ball`, proof, hint.** For the behaviour at `0`: `ρ^νJ_ν(aρ) = a^ν ρ^{2ν} besselJEntire ν (a²ρ²)` and `2ν = d`, so it is a smooth function of `ρ` that vanishes at `0`; this treats `d = 1` and `d ≥ 2` together.
14. **`proposition3`, proof.** Correct (the powers of `|Λ|` cancel: `2 - 1 + s/d - 1 - s/d = 0`). No change.

## 4. Coverage of the paper
| Paper | Lean | |
|---|---|---|
| Theorem 2 | `theorem2` | more general (values `∞`, level sets of infinite measure) |
| `f^* = g^* = χ_{D^*}` | `rearrangement_indicator_one` | yes |
| `ω_{d-1}`, `D^* = B(0,r_d)` | `sphereArea`, `volume_ball_rearrangement` | yes; the equality `{ω_{d-1}∣x∣^d < d∣D∣} = B(0,r_d)` itself is not stated (trivial) |
| the ball is the optimal domain | `contEnergy_le_ball` | yes (the paper claims no uniqueness) |
| Proposition 3, `∣D∣∣Λ∣ = 1` and the first formula | `proposition3` | yes |
| Proposition 3, value of the integral, both forms | `integral_realBesselJ_sq`, `…_eq_hypergeometric` | yes |
| proof: `f̂_s`, energy of `K`, `χ̂_B` | `integral_norm_sub_rpow_eq_fourier`, `fourier_indicator_ball` | yes; the transform of `∣x∣^{-s}` only through its use |

15. **M08, `secondOrderTerm_le_contEnergy`, minor (seen while checking the use of Theorem 2).** Section 2.1 says "any bounded domain", and a bounded domain can have a boundary of positive measure; the Lean statement assumes `IsOpen D` and `volume (frontier D) = 0`. The full claim is true and easy: prove `secondOrderTerm_le_constA` first, from Proposition 2 for the ball; then, for every bounded measurable `D` with `|Λ||D| = 1`, `contEnergy_le_ball` and `proposition3` give the bound. Fix: replace `hD` and `hf` by `MeasurableSet D`, and exchange the order of the proofs.

## 5. For NOTEBOOK: the paper itself (page of the PDF file)
* p. 13, Theorem 2: `f, g` must be measurable, with level sets of finite measure (Lieb–Loss: vanishing at infinity) for the usual `f^*`; `H` is a function on `[0,∞)`, not on `ℝ^d`. "Symmetrically decreasing" means nonincreasing.
* p. 13: "surface measure of the unit **ball** `S^{d-1}`": unit **sphere**. "The larger potential": the largest energy.
* p. 13, Section 2.1: "any bounded domain", but Proposition 2 needs a boundary of measure zero. True for all, by Theorem 2 (finding 15). Also `ℰ(N) ≤ 𝔼_{ω∈(ℝ^d)^N}`: the process has `t_N` points, not `N`; the comparison with (2) is along `t_N`, and `t_N/N → 1`.
* p. 14, Proposition 3: the range `0 < s < d` is missing (at `s = d` the integral diverges; for `s ≤ 0`, `I_ν^D(d-s)` does).
* p. 14, proof: "for any `K ⊂ ℝ^d`": bounded and measurable, `0 < s < d`. The equality `(f_s ∗ χ_K, χ_K) = (f̂_s χ̂_K, χ̂_K)` "in distributional sense" is not justified: `χ_K` is not a Schwartz function. The blueprint proves it with Gaussians and Tonelli.
* p. 14, proof: the identity is applied with `d - s` in place of `s`, with `(π^{s-d/2}Γ((d-s)/2)/Γ(s/2))·(π^{d/2-s}Γ(s/2)/Γ((d-s)/2)) = 1` and polar coordinates; the paper does not say it. The formula for `χ̂_{B(0,r)}` is for `ξ ≠ 0`.
* p. 14: the two values of the integral are correct (checked numerically). I could not consult [7, p. 47, (4)], so the reference is not verified. Simplification: the value is `Γ((d-s)/2)Γ((s+1)/2)/(2√π Γ(s/2+1)Γ((d+s)/2+1))`, and Neumann + Weber give it without tables or `₂F₁`.
* The errors that are in both the PDF and the TeX are listed at the end of `reviews/tex_vs_pdf.md`.
