# M05 — Riemann sums and Proposition 2
Files `Energy/RiemannSum.lean`, `Energy/Asymptotic.lean`. `L` is the lattice of frequencies (`Λ^*` in the paper), `h = N^{-1/d}`, `κ N = L ∩ N^{1/d}D`.

## `RiemannSum.lean`
Fix a bounded fundamental domain `P` of `L` (`ZLattice.isAddFundamentalDomain (b : Basis ι ℤ L)`, the domain is `ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)`; `ZSpan.floor` has values in `span ℤ (range (b.ofZLatticeBasis ℝ L)) = L`, `Basis.ofZLatticeBasis_span`), `P ⊆ B(0,ρ)`, `|P| = |L|`. For `x ∈ ℝ^d` let `[x] ∈ L` be the unique point with `x - [x] ∈ P` (`ZSpan.floor`), and `r_h(x) = h[x/h]`. Then `|r_h(x) - x| ≤ ρh`, `r_h` is measurable (countably many values, and the preimage of `hw` is `h(w + P)`), and for
every `φ` with finitely many nonzero values on `hL`: `∑_{w∈L} φ(hw) · h^d|L| = ∫ φ(r_h(x))dx` (`IsAddFundamentalDomain.integral_eq_tsum`, scaling).
1. `tendsto_card_div`: `φ = 𝟙_D`. As `h → 0`, `𝟙_D(r_h(x)) → 𝟙_D(x)` for `x ∉ ∂D`, so a.e.; dominated by the indicator of a ball. So `h^d|L|·#κ_N → |D|`, `h^d = 1/N`.
   (For Mathlib's `ZLattice.covolume.tendsto_card_div_pow'` the dilations are by integers, so it is not enough: `N^{1/d}` is not an integer.)
2. `tendsto_sum_sum_of_continuous`: the same in `ℝ^d × ℝ^d` with `φ(x,y) = 𝟙_D(x)𝟙_D(y)g(x-y)`: `h^{2d}|L|²∑∑ = ∫∫ φ(r_h x, r_h y)dxdy → ∫∫φ`, dominated convergence, `g` is bounded on the bounded set `D - D + B(0,2ρ)`. Then Fubini for the iterated integral.
3. `finite_inter_smul`: discrete and bounded (`ZSpan`/`Metric.finite_isBounded_inter_isClosed`). `integrableOn_norm_sub_rpow`: `∫_{D×D} ≤ |D| ∫_{|z|≤diam D}|z|^{-t}dz < ∞` for `t < d` (`TauCeti.integrableOn_norm_rpow_ball`, `TauCeti.integral_norm_rpow_ball`, `TauCeti.integrableOn_norm_sub_rpow_ball` in `TauCeti/MeasureTheory/Integral/NormRpow.lean`, also for items 4 and 5; for `t ≤ 0` the function is bounded).
4. `exists_sum_norm_rpow_le`. Let `m = min{|w| : w ∈ L\{0}} > 0`; we may assume `R ≥ m`. *Far points* `|w| ≥ 2ρ`: for `y ∈ w + P`, `|y| ≤ (3/2)|w|`, so `|w|^{-t} ≤ (3/2)^t|y|^{-t}` and, the cells being disjoint,
   `∑ ≤ (3/2)^t|L|⁻¹∫_{|y|≤3R/2}|y|^{-t}dy = C R^{d-t}`. *Near points* `|w| < 2ρ`: at most `M` of them, each term `≤ m^{-t}`, and `m^{-t} ≤ m^{-d}R^{d-t}`.
   This corrects the paper: it bounds the sum by the integral over `{|x-y| ≤ ε} ∩ D×D`, but the cells leave `D` and the distances may double. NOTEBOOK. (The paper's splitting `|z-z'| ≤ 2√d` / `> 2√d` is the splitting near/far here.)
5. `tendsto_sum_sum_norm_rpow` (paper's argument). For `0 < ε < 1` put `g_ε(z) = max(|z|,ε)^{-t}`, continuous. Let `S_N` be the sum of the statement and `S_N^ε` the one of `g_ε` with the diagonal. Then `S_N^ε → |L|⁻²∫∫g_ε` by 2, and
   `|S_N - S_N^ε| ≤ N^{-2}#κ_N ε^{-t} + N^{-2}∑_{w∈κ_N}∑_{0<|w-w'|≤εN^{1/d}}(h|w-w'|)^{-t} ≤ (#κ_N/N)(ε^{-t}/N + Cε^{d-t})`, as `N^{-1}N^{t/d}(εN^{1/d})^{d-t} = ε^{d-t}`. Also `0 ≤ ∫∫|x-y|^{-t} - ∫∫g_ε ≤ |D|∫_{|z|≤ε}|z|^{-t}dz = C'ε^{d-t}`.
   `#κ_N/N` is bounded. Let `N → ∞`, then `ε → 0`.

## `Asymptotic.lean`
* `dualMeasure_fundamentalDomain`: `|Λ|·|Λ^*| = 1` (`covolume_dualLattice`). `exists_frequencies`: `finite_inter_smul`. `tendsto_card_frequencies`: 1 with `|L| = 1/|Λ|`: `|D||Λ| = 1`.
* `proposition2`. With `t = d - s`, Theorem 1 gives `𝔼E = c(t_N² - t_N) - k S`, `S = ∑_{w≠w'}|w-w'|^{-t} = N²N^{-t/d}S_N = N^{1+s/d}S_N` for `N ≥ 1`, and `S_N → |Λ|²∫∫_{D×D}|x-y|^{-t}dxdy = I_ν^D(d-s)`. As `t_N/N → 1`, `S = t_N^{1+s/d}(I_ν^D(d-s) + o(1))`; and `c t_N = o(t_N^{1+s/d})` because `s > 0`
  and `t_N → ∞`. (The paper writes `o(t_N^{1+d/s})` once: misprint. NOTEBOOK.)

## Implementation notes
* The step functions of item 2 are `pairStep` (an indicator composed with `x ↦ r_h(x)`); the convergence of their integrals is `tendsto_integral_pairStep`, and their value is `integral_pairStep`.
* Item 4: the near and far points are the private lemmas `exists_sum_norm_rpow_le_of_norm_le` and `exists_sum_norm_rpow_le_of_le_norm`. It is not assumed that `R ≥ m`: if the set of points is not empty this holds, and otherwise there is nothing to prove.
* Item 5: the limit of the truncated energies is obtained by dominated convergence, without the rate `C'ε^{d-t}` (`tendsto_integral_max_norm_sub_rpow`); the comparison at one point is `abs_sum_sub_sum_max_le`.
* `contEnergy_dualMeasure` (`I_ν^D = |Λ|² ∫∫`) is a new public lemma of `RiemannSum.lean`. `finite_inter_smul` no longer assumes that `L` has full rank.
* `proposition2`: the asymptotic computation is the private lemma `isLittleO_two_terms`, the scaling of the sum is `sum_one_div_norm_rpow`.
