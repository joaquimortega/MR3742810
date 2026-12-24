# M03 — The Epstein zeta function
File `Potential/Epstein.lean`. Paper: Section 1.3 (`ζ_Λ(0) = -1`, residue, continuation "as in (1)"), Remark 2 (Terras), and the identity behind `C_{s,d} ≤ ζ_Λ(s)`, which the paper quotes from [9, Corollary 3]. The paper gives no proofs here.

Let `N₀(s) = ∑_{v≠0} nearTerm s |v|`, `N₁(s) = |Λ|⁻¹ ∑_{w≠0} farTerm d s |w|`. Both are entire in `s` (same estimates as in M02, `differentiable_periodicRiesz`; all the `|v|`, `|w|` are `> 0`).
Export from `Potential/Basic.lean` if useful: a lemma "`s ↦ ∑_i nearTerm s r_i` is entire if `r_i > 0` and `∑ e^{-c r_i²} < ∞`"; if it is private there, repeat it.
`ζ_Λ(s) = N₀(s) + N₁(s) - 1/Γ(s/2+1) - 2π^{d/2}|Λ|⁻¹/(Γ(s/2)(d-s))`.
* `epsteinZeta_eq_tsum` (`Re s > d`): as `periodicRiesz_eq_epsteinHurwitz_add` with `x = 0` and without the term `v = 0`: `∑_{v≠0}∫_0^1 e^{-|v|²t}t^{s/2-1} = ∫_0^1 (∑_v e^{-|v|²t} - 1) t^{s/2-1}`, Poisson, and `∫_0^1 t^{s/2-1}dt/Γ(s/2) = (2/s)/Γ(s/2) = 1/Γ(s/2+1)`
  (`Complex.Gamma_add_one`, `s ≠ 0`).
* `differentiableOn_epsteinZeta`: `1/Γ` is entire; `d - s ≠ 0`.
* `epsteinZeta_zero`: at `s = 0` every term has the factor `1/Γ(0) = 0` (in Lean `Complex.Gamma_zero`, `div_zero`), and `1/Γ(1) = 1`. For `d = 0` too: the last term is `0/0 = 0`. 
* `tendsto_sub_mul_epsteinZeta`: `(s-d)·(holomorphic) → 0`, and `-(s-d)·2π^{d/2}|Λ|⁻¹/(Γ(s/2)(d-s)) = 2π^{d/2}|Λ|⁻¹/Γ(s/2) → 2π^{d/2}|Λ|⁻¹/Γ(d/2)`; `ω_{d-1} = dπ^{d/2}/Γ(d/2+1) = 2π^{d/2}/Γ(d/2)`. The paper omits `|Λ|⁻¹` (true when `|Λ| = 1`). NOTEBOOK.
* `epsteinZeta_im`: all the terms are real for real `s`.
* `sum_periodicRiesz_division_points`. For `Re s > d`: `(x, v) ↦ x + v` is a bijection of `R × Λ` onto `m⁻¹Λ \ Λ` (`hR`, `hR'`), so
  `∑_{x∈R} ζ_Λ(s;x) = ∑_{y ∈ m⁻¹Λ, y≠0} |y|^{-s} - ∑_{y∈Λ, y≠0}|y|^{-s} = (m^s - 1) ζ_Λ(s)` (absolutely convergent), and add `R.card` times the constant of `periodicRiesz_eq_epsteinHurwitz_add`.
  Both sides are holomorphic in `ℂ \ {d}`, which is connected (`isConnected_compl_singleton_of_one_lt_rank`): `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`. (The constant `1/(Γ(s/2)(d-s))` is holomorphic there.)
* `epsteinZeta_pos_of_short_vector`. Let `|Λ| = 1`, `s = δd`, `0 < s < d`.
  1. *Moving the cut from `1` to `π`.* On `[1, π]`, Poisson says `∑_{v≠0} e^{-|v|²t} = (π/t)^{d/2}(1 + ∑_{w≠0} e^{-π²|w|²/t}) - 1`. Multiply by `t^{s/2-1}` and integrate over `[1,π]` (all terms are positive):
     `∑_{v≠0}∫_1^π e^{-|v|²t}t^{s/2-1}dt = ∑_{w≠0}∫_1^π(π/t)^{d/2}e^{-π²|w|²/t}t^{s/2-1}dt + (2π^{d/2}/(d-s))(1-π^{(s-d)/2}) - (2/s)(π^{s/2}-1)`.
     Therefore `Γ(s/2)ζ_Λ(s) = ∑_{v≠0}∫_π^∞ e^{-|v|²t}t^{s/2-1}dt + ∑_{w≠0}∫_0^π(…)dt - 2π^{s/2}(1/s + 1/(d-s))`.
     Only the inequality `≥` with the terms of one pair `±v` is needed: `Γ(s/2)ζ_Λ(s) ≥ 2π^{s/2}[∫_1^∞ e^{-π|v|²τ}τ^{s/2-1}dτ - 1/s - 1/(d-s)]` (substitute `t = πτ`).
  2. By hypothesis `π|v|² ≤ s/(2e)`. So `∫_1^∞ e^{-π|v|²τ}τ^{s/2-1}dτ ≥ ∫_1^∞ e^{-sτ/(2e)}τ^{s/2-1}dτ`; with `τ = eσ`, and restricting to `1 ≤ σ ≤ 1 + s^{-1/2}`, the integrand is `(σe^{1-σ})^{s/2}σ^{-1}` and `log σ + 1 - σ ≥ -(σ-1)²/2 ≥ -1/(2s)`
     for these `σ`. So the integral is `≥ e^{-1/4} s^{-1/2}/(1+s^{-1/2}) ≥ e^{-1/4}/(2√s)` for `s ≥ 1`.
  3. `e^{-1/4}/(2√(δd)) > 1/(δd) + 1/((1-δ)d)` for `d` large, depending only on `δ`.

## Implementation notes
* Files: `Potential/Epstein.lean` has the statements; the sum over the division points in the half-plane `Re s > d` is in `Potential/DivisionPoints.lean` and the positivity in `Potential/ShortVector.lean`. The holomorphy lemmas come from `Potential/Sums.lean`.
* `epsteinZeta_eq_tsum` is `tsum_integral_Ioc_exp_eq` of M02 at `x = 0` (which may belong to `Λ`), minus the term `v = 0`.
* The bijection used for the division points is onto `Λ \ {0}`: `(x, v) ↦ m (x + v)` on `R × Λ` together with `v ↦ m v` on `Λ \ {0}`.
* `epsteinZeta_pos_of_short_vector`, step 1: there is no identity on `[1, π]`. Only a lower bound is needed, so the terms `w ≠ 0` of the dual lattice are dropped in the Poisson formula before integrating: `∑_{v ∈ Λ} e^{-t|v|²} ≥ (π/t)^{d/2}`.
* The condition `|v|² ≤ δd/(2πe)` is not the one printed in Remark 2, see item 1.15 of `NOTEBOOK.md`.
