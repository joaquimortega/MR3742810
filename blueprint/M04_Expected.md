# M04 — The expected energy
Files `Energy/Expected.lean`, `Energy/Examples.lean`. Paper: beginning of Section 2, Theorem 1, Remark 1, Section 1.2.2.

## `Expected.lean`
Notation `F = periodicRiesz (latticeOf b) s`, `f = Re F`, `K = latticeKernel κ`, `t = κ.card`, `μ = torusMeasure b`.
1. `K` is a projection kernel with trace `t` (`isProjectionKernel_latticeKernel`), `K(u,u) = t`, so `intensityTwo K (u,v) = t² - |K(u,v)|²`, bounded by `t²`.
2. `g(u,v) = f(u - v)` is integrable for `μ ⊗ μ`: measurable (`measurable_periodicRiesz`), and for fixed `v`, `∫|f(u-v)|dμ(u) = ∫|f|dμ` by periodicity, `integrable_torusMeasure_add_right` and `integral_torusMeasure_add_right` (for real functions) (`integrable_prod_iff'`). So `intensityTwo K · g` is integrable: `proposition1_real` gives
   `integrable_energy_dppMeasure` and `𝔼E = ∫∫ (t² - |K(u,v)|²) f(u-v)`. (The paper applies Proposition 1, stated for `f ≥ 0`, to `F`, which changes sign: this is the justification. NOTEBOOK.) In `energy` the sum is `∑_k ∑_{j≠k} f(ω_k - ω_j)`: the same form as in Proposition 1.
3. Formula (3): `∫∫ f(u-v) = meanConst` (real part of `integral_integral_periodicRiesz_sub`), and `|K(u,v)|² = |K(u-v,0)|²`, so `∫∫|K(u,v)|²f(u-v)dμ(u)dμ(v) = ∫|K(u,0)|²f(u)dμ(u)` by translation invariance for each `v` (the function `u ↦ |K(u,0)|² f(u)` is periodic as `κ ⊆ Λ^*`).
   `integral_energy_dppMeasure` is step 2 in the form of the paper. `integral_energy_dppMeasure_le_uniform`: `theorem1`, `integral_energy_uniform`, and `fourierConst > 0`, the sum is `≥ 0`.
4. Theorem 1: `|K(u,0)|² = ∑_{w,w'∈κ} e^{2πi⟨u,w-w'⟩}`; integrate against `F` termwise with `integral_periodicRiesz` (for `w = w'`, `t` terms) and `integral_periodicRiesz_mul_exp` (`η = w-w'`). So the integral in (3) is `meanConst·t + fourierConst |Λ|⁻¹ ∑_{w≠w'}|w-w'|^{s-d}`. Rearrange the constants.
5. `integral_energy_uniform`: `ω_k, ω_j` are independent with law `μ` for `k ≠ j`; the law of `(ω_k,ω_j)` is `μ⊗μ` (`measurePreserving_eval`-type lemma for two coordinates, or `iIndepFun_pi`), each of the `n² - n` terms is `meanConst`.
6. `sum_pair_maximal_iff`: the sum over a pair is `2/|w-w'|^{d-s}`, `d - s > 0`, strictly decreasing in `|w-w'|`. `←`: `z - z' ∈ Λ^* \ {0}`. `→`: take the pair `(z, 0)`.

## `Examples.lean` (`Λ = ℤ^d`)
* `mem_latticeOf_stdBasis`: `Submodule.mem_span_range_iff_exists_fun`. `dualLattice_stdBasis`: `ZLattice.dual_span_orthonormalBasis`.
* `card_cubeFrequencies`: `Finset.card_map`, `Pi.card_Icc`, `Int.card_Icc`.
* `latticeKernel_cubeFrequencies`: the exponential of a sum is a product, `Finset.prod_univ_sum` (`Fintype.piFinset`; `Icc` of a pi type is `piFinset`), and in one variable `∑_{k=-N}^N e^{2πikx} = sin((2N+1)πx)/sin(πx)` (geometric sum: multiply by `e^{πix}-e^{-πix}`, telescopes; induction on `N`; `sin(πx) ≠ 0` as `x ∉ ℤ`).
  The paper prints the Dirichlet kernel for period `2π`. NOTEBOOK.
* `mem_sphereFrequencies`: `n_i² ≤ N` implies `|n_i| ≤ N`. `card_sphereFrequencies_two_four`: `decide` (81 cases) or `rfl`.
* `linearIndependent_exp`: orthonormality in `L²(Ω)`, or distinct characters (`linearIndependent_monoidHom`).
* `finrank_span_exp`: `finrank_span_set_eq_card`/`finrank_span_finset_eq_card` with `linearIndependent_exp` (the characters are different, so the image has the same cardinal). `intVec n` is `TauCeti.latticePoint n` by `rfl`: use the lemmas of Tau Ceti for it.
* `mem_span_exp_iff`. `→`: `laplacian_exp_add`, linearity. `←`: let `f` be `C²`, periodic, `Δf = -4π²N f`, and `c_n = ∫_Ω f \bar e_n dμ`.
  1. If `h` is `C¹` and periodic, `∫_Ω ∂_j h dμ = 0`: `a ↦ ∫_Ω h(u + a e_j)dμ(u)` is constant; differentiate under the integral at `a = 0`. Apply it to `∂_j f · \bar e_n` and `f · ∂_j \bar e_n`: `∫ Δf \bar e_n = ∫ f Δ\bar e_n = -4π²|n|²c_n`. So `(|n|² - N)c_n = 0`.
  2. `g = f - ∑_{|n|²=N} c_n e_n` is continuous, periodic and all its Fourier coefficients vanish, so `g = 0`: descend to `UnitAddTorus (Fin d)` with the public API of `TauCeti/Analysis/Fourier/Torus/Projection.lean` (`TauCeti.UnitAddTorus.proj`, `proj_eq_proj_iff`, `proj_surjective`, `mFourier_proj`, `UnitAddTorus.measurePreserving_toEuclideanSpaceIoc`); the descended function is continuous by `TauCeti.UnitAddTorus.isOpenQuotientMap_coe`,
     its coefficients are the `c_n` by `mFourierCoeff_eq_integral_volume` (`TauCeti/MeasureTheory/Measure/Haar/UnitAddTorus.lean`), because `[0,1]^d` and `ZSpan.fundamentalDomain (stdBasis d)` differ by a null set and `volume Ω = 1`. There `mFourierCoeff = 0` for all `n` implies `g = 0` (`UnitAddTorus.hasSum_mFourier_series_of_summable`, the coefficients are summable).

## Implementation notes
* `Expected.lean`: the new public lemma `meanConst_eq_div` rewrites the constant of Theorem 1, `2π^{d/2}/(Γ(s/2)(d-s)|Λ|)`, as `meanConst`. In `integral_energy_uniform` the law of `(ω_k, ω_j)` is `TauCeti.measurePreserving_eval_pair`.
* `Examples.lean`: `intVec_injective` is a new public lemma. The proof of `mem_span_exp_iff` is split into `contDiff_periodic_laplacian_of_mem_span` (`→`), `integral_laplacian_mul_character` and `integral_mul_character_eq_zero` (step 1), and `eq_sum_character` (step 2).
* Step 2 is the statement `TauCeti.UnitAddTorus.eq_zero_of_forall_setIntegral_mFourier_mul_eq_zero` (`TauCeti/Analysis/Fourier/Torus/Periodic.lean`), for `d → ℝ`. That module is not compiled in the shared packages, so `eq_zero_of_integral_mul_character` keeps its own proof.
