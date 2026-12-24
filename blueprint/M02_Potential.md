# M02 — Lattices and the periodic Riesz potential
Files `Potential/Lattice.lean`, `Potential/Basic.lean`, `Potential/Fourier.lean`. Paper: Sections 1.1, 1.2.1, the formula before (3), and the integrals in the proof of Theorem 1.

## `Lattice.lean`
* `dualLattice_eq_dual`: `ZLattice.mem_dual`. Instances: rewrite and use the instances of Tau Ceti for `ZLattice.dual`. `covolume_dualLattice`: `ZLattice.covolume_dual`.
* `covolume_latticeOf`: `ZLattice.covolume_eq_measure_fundamentalDomain` with `ZSpan.isAddFundamentalDomain`, then `ZSpan.measureReal_fundamentalDomain b volume b₀`, `b₀` the standard orthonormal basis, whose domain has volume `1` (`ZSpan.fundamentalDomain_ae_parallelepiped`, `OrthonormalBasis.volume_parallelepiped`); `ZSpan.volume_fundamentalDomain` is only for `ι → ℝ` (determinant of the matrix of `b` in the standard basis, `toMatrix`), or `ZLattice.covolume_eq_det_mul_measureReal`.
* `IsProbabilityMeasure`: `0 < volume Ω < ∞` (`ZSpan.measure_fundamentalDomain_ne_zero`, `ZSpan.fundamentalDomain_isBounded`). Note `volume.real Ω = |Λ|`, so `∫ f dμ = |Λ|⁻¹ ∫_Ω f`.
* `integral_tsum_torusMeasure` (unfolding): `MeasureTheory.IsAddFundamentalDomain.integral_eq_tsum''` and `integral_tsum` (or `hasSum_integral_of_summable_integral_norm`): `∫_Ω ∑_v f(u+v) du = ∑_v ∫_Ω f(u+v) du = ∫ f`. The action is by left addition; use `add_comm`.
* `integral_torusMeasure_add_right`: `IsAddFundamentalDomain.setIntegral_eq` for `Ω` and `Ω + a`, or directly `ZSpan`; the translate of a fundamental domain is one.
* `integral_exp_torusMeasure`: for `w = 0` clear. For `w ≠ 0` choose `a` with `e^{2πi⟨a,w⟩} = -1` (`a = w/(2|w|²)`). The function is `Λ`-periodic because `⟨v,w⟩ ∈ ℤ`. By the translation lemma `I = e^{2πi⟨a,w⟩} I = -I`, so `I = 0`.
* orthonormality: `e_w conj(e_{w'}) = e_{w-w'}` and `w - w' ∈ Λ^*`.
* `laplacian_exp_add`: `Δ` is the sum of the second derivatives along the standard basis (`InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis` or similar), and `∂_j² e^{2πi⟨u,w⟩} = -4π² w_j² e^{…}`.
* `isProjectionKernel_latticeKernel`: `K(u,v) = ∑_{w∈κ} e_w(u) conj(e_w(v))`; this is `isProjectionKernel_of_orthonormal` of M01 with `φ = e_w` reindexed by `Fin κ.card`, or directly from orthonormality. (To avoid the import of `Dpp/Projection` prove the four fields directly.)

* `mem_dualLattice_latticeOf`: `(A^t x)_i = ⟨x, b_i⟩`; the condition for all `v ∈ Λ` follows from the one for the `b_i` (`Submodule.span_induction`), or `ZLattice.dual_span_basis`.
* State here once, for M02 and M03: sums over `dualLattice Λ` are sums over `ZLattice.dual Λ` (`Equiv.setCongr`/`tsum_congr_set_coe` with `dualLattice_eq_dual`).

## `Basic.lean`
* `summable_norm_epsteinHurwitz`: `‖r^{-s}‖ = r^{-Re s}` for `r > 0`, `ZLattice.summable_norm_sub_rpow` with `-x`. (For `r = 0` the term is `0`, one index.)
Put `σ = Re s`. `|t^{s/2-1}| = t^{σ/2-1}` for `t > 0`.
* `not_summable_norm_rpow`: if `s ≤ 0` the terms do not tend to `0` (`Λ` infinite as `d > 0`, `|x+v| → ∞`). If `0 < s ≤ d`: let `r` be the diameter of the domain `Ω`. If `|x+v| ≥ 2r` and `y ∈ x + v + Ω`, then `|y| ≥ |x+v| - r ≥ |x+v|/2`, so `|x+v|^{-s} ≥ 2^{-s}|y|^{-s}`. These cells cover `{|y| > 3r}`, so
  `∑_v |x+v|^{-s} ≥ 2^{-s}|Λ|⁻¹∫_{|y|>3r}|y|^{-s}dy = ∞`. Alternative by counting: `ZLattice.covolume.tendsto_card_div_pow'` (Mathlib) is a two-sided asymptotic formula. Any proof is accepted (not in the paper).
* `summable_norm_nearTerm`: for `|x+v| ≥ 1`, `e^{-r²t} ≤ e^{-r²/2} e^{-t/2}` for `t ≥ 1` and `r ≥ 1`, so `|nearTerm s r| ≤ C_s e^{-r²/2}`; sum: `ZLattice.summable_exp_neg_mul_norm_add_sq`. Only finitely many `v` have `|x+v| < 1`.
* `summable_norm_farTerm`: substitution is not needed: for `0 < t ≤ 1`, `e^{-π²r²/t} ≤ e^{-π²r²/2} e^{-π²r²/(2t)}`, and for `r ≥ r₀ = min |w| > 0`, `(π/t)^{d/2} t^{σ/2-1} e^{-π²r₀²/(2t)}` is bounded on `(0,1]`. So `|farTerm d s r| ≤ C e^{-π²r²/2}`.
* `differentiable_periodicRiesz` (entire in `s`): the integrands are entire in `s`, `1/Γ(s/2)` is entire (`Complex.differentiable_one_div_Gamma`), and for `|s| ≤ R` the bounds above are uniform (replace `t^{σ/2-1}` by `t^{R/2+1}` for `t ≥ 1` and by `t^{-R/2-1}` for `t ≤ 1`). Termwise:
  `hasDerivAt_integral_of_dominated_loc_of_deriv_le` or `differentiableOn_integral_of_…`; the sums: `differentiableOn_tsum_of_summable_norm` on balls. Take `1/Γ(s/2)` out of the integrals first. The derivative of the integrand has a factor `log t`: `|log t| ≤ t` for `t ≥ 1`, and `|log t| ≤ 1/t` for `t ≤ 1` is absorbed by `e^{-π²r²/t}`. State the result as an exported lemma: "`s ↦ ∑_i nearTerm s r_i` is entire if `r_i > 0` and `∑ e^{-r_i²/2} < ∞`", and the same for `farTerm`; M03 uses them. The finitely many `v` with `|x+v| < 1` need their own bound.
  As `x ∉ Λ`, all `|x+v| > 0`, so also the finitely many near terms are integrable.
* `periodicRiesz_eq_epsteinHurwitz_add` (`Re s > d`). For `r > 0`: `r^{-s} = Γ(s/2)⁻¹ ∫_0^∞ e^{-r²t} t^{s/2-1} dt` (`Complex.integral_cpow_mul_exp_neg_mul_Ioi`). So `ζ_Λ(s;x) = ∑_v nearTerm + ∑_v ∫_0^1 e^{-|x+v|²t} t^{s/2-1}/Γ(s/2) dt`.
  In the second sum interchange (absolute convergence: `∑_v ∫_0^1 e^{-|x+v|²t}t^{σ/2-1} ≤ ∑_v Γ(σ/2)|x+v|^{-σ} < ∞` as `σ > d`, `ZLattice.summable_norm_sub_rpow`), and use Poisson for the Gaussian `f(y) = e^{-t|y|²}`:
  `∑_v e^{-t|x+v|²} = |Λ|⁻¹ ∑_{w∈Λ^*} (π/t)^{d/2} e^{-π²|w|²/t} e^{2πi⟨x,w⟩}` (`SchwartzMap.tsum_eq_tsum_dual_fourier`, Gaussian Schwartz function in `TauCeti/Analysis/Distribution/SchwartzSpace/Gaussian`, `fourier_gaussian_innerProductSpace`).
  The term `w = 0` gives `|Λ|⁻¹ π^{d/2} ∫_0^1 t^{(s-d)/2-1} dt/Γ(s/2) = 2π^{d/2}|Λ|⁻¹/(Γ(s/2)(s-d))`; the others give the second sum in (1) (interchange: absolutely convergent by the bound of `summable_norm_farTerm`). Subtract.
* `periodicRiesz_add_mem`: reindex `v ↦ v + v₀` in the first sum; `⟨v₀,w⟩ ∈ ℤ` in the second. `periodicRiesz_neg`: reindex by `v ↦ -v` and `w ↦ -w`.
* `periodicRiesz_im`: for real `s`, `nearTerm`, `farTerm` are real; the second sum equals its conjugate by `w ↦ -w`.
* `continuousOn_periodicRiesz`: `nearTerm s` is continuous on `(0,∞)` (dominated convergence); on a ball `B(x₀,ε)` away from `Λ`, `|nearTerm s |x+v|| ≤ C e^{-|x+v|²/2} ≤ C' e^{-|x₀+v|²/4}` for all but finitely many `v`: `continuousOn_tsum`. The second sum: `continuous_tsum`.
* `tendsto_periodicRiesz_nhdsWithin`: by periodicity `v = 0`. All the terms except `nearTerm s |x|` form a function continuous at `0`, and for `s > 0`, `nearTerm s r = Γ(s/2)⁻¹∫_1^∞ e^{-r²t}t^{s/2-1}dt ≥ Γ(s/2)⁻¹ e^{-1} ∫_1^{1/r²} t^{s/2-1}dt → ∞`.
* `exists_le_periodicRiesz_re`: the first sum is `≥ 0` (`Γ(s/2) > 0`; also with the junk value `0`); the second is `≥ -|Λ|⁻¹ ∑ |farTerm|`.
* `measurable_periodicRiesz`: `continuousOn` on the open set `Λᶜ` and `Λ` countable (`Measurable.piecewise`/`measurable_of_…`). (There is no `Measurable.tsum` for complex series in Mathlib.)

## `Fourier.lean`
* `integral_exp_neg_sq_div_mul_rpow`: substitute `t = c²/u` (`integral_comp_rpow_Ioi` with exponent `-1`, `integral_comp_mul_left_Ioi`): `∫_0^∞ e^{-u} (c²/u)^α c² u^{-2} du = c^{2α+2} Γ(-α-1)`.
* `integral_pi_div_rpow_mul_rpow`: `π^{d/2} ∫_1^∞ t^{(s-d)/2-1} dt = 2π^{d/2}/(d-s)` (`integral_Ioi_rpow_of_lt`).
* Key integral (as in the paper). For `η ∈ Λ^*`, `e_η(u) = e^{2πi⟨u,η⟩}` is `Λ`-periodic, so by unfolding, for `t > 0`,
  `∑_v ∫_Ω e^{-|u+v|²t} e_η(u) dμ(u) = |Λ|⁻¹ ∫_{ℝ^d} e^{-|u|²t} e_η(u) du = |Λ|⁻¹ (π/t)^{d/2} e^{-π²|η|²/t}`. (G)
  `integrable_periodicRiesz`: the first sum is `≥ 0`, and by Tonelli and (G) with `η = 0` its integral is `(|Λ|Γ(s/2))⁻¹ ∫_1^∞ (π/t)^{d/2}t^{s/2-1}dt = 2π^{d/2}/((d-s)|Λ|Γ(s/2)) < ∞`: here `s < d` is used. The second sum is bounded.
  Work a.e.: `Λ ∩ Ω` is a null set.
  `integral_periodicRiesz_mul_exp`: first sum: Fubini (justified by the previous line) and (G): `|Λ|⁻¹∫_1^∞ (π/t)^{d/2} e^{-π²|η|²/t} t^{s/2-1}/Γ(s/2) dt`. Second sum: uniformly convergent, integrate termwise with `integral_exp_torusMeasure`: only `w = -η` survives:
  `|Λ|⁻¹ farTerm d s |η|`, which is the same integral over `(0,1]`. The sum is `|Λ|⁻¹ π^{d/2}/Γ(s/2) ∫_0^∞ t^{(s-d)/2-1} e^{-π²|η|²/t}dt = |Λ|⁻¹ π^{d/2}/Γ(s/2) (π|η|)^{s-d} Γ((d-s)/2)` with `α = (s-d)/2-1 < -1`, `c = π|η|`.
  `integral_periodicRiesz` (`η = 0`): the second sum gives `0`, the first `meanConst`.
* `integral_integral_periodicRiesz_sub`: for fixed `u`, `v ↦ F(u - v)` is periodic; by evenness and translation invariance the inner integral is `∫ F dμ`.

## Implementation notes
* Files: `Potential/Basic.lean` only gathers `Potential/Sums` (convergence, holomorphy, splitting of `r^{-s}`), `Potential/Poisson` (Poisson summation, `periodicRiesz_eq_epsteinHurwitz_add`) and `Potential/Regularity` (periodicity, continuity, behaviour at `Λ`).
* `isProjectionKernel_latticeKernel` uses `isProjectionKernel_of_orthonormal` of M01, so `Lattice` imports `Dpp/Projection`.
* The sums over `dualLattice Λ` are not rewritten as sums over `ZLattice.dual Λ`; only `dualLattice_eq_dual` is needed. The lemmas `dualLatticeNeZeroEquiv`, `tsum_dualLattice(_ne_zero)` and `summable_dualLattice(_ne_zero)_iff` were not used and are removed.
* All the convergence statements rest on one criterion, `∑_i e^{-r_i²/2} < ∞` (`summable_norm_nearTerm_of_summable`, `summable_norm_farTerm_of_summable`). The holomorphy in `s` (`differentiable_tsum_nearTerm`, `differentiable_tsum_mul_farTerm`, which need `r_i ≠ 0`) uses the differentiability of the Mellin transform, so there is no differentiation under the integral sign and no factor `log t`.
* `not_summable_norm_rpow`: there is no separate case `s ≤ 0`. Convergence for some `s ≤ d` gives convergence for `s = d`, and then `|y|^{-d}` would be integrable at infinity.
* `tendsto_periodicRiesz_nhdsWithin`: the continuity of the other terms is not needed; for `s > 0` all the near terms are nonnegative and the second sum is bounded.
* `Fourier`: unfolding is applied to `x ↦ nearTerm s ‖x‖ e^{2πi⟨x,η⟩}` and Fubini is used on `ℝ^d × (1, ∞)`, so the lattice sum is not interchanged with the integral in `t`. See also item 1.2 of `NOTEBOOK.md`.
