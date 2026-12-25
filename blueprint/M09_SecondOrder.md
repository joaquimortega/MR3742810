# M09 — Existence of `C_{s,d}` (formula (2))
The theorem of Hardin, Saff, Simanek and Su (Int. Math. Res. Not. 2017), quoted in the paper as (2). **The proof below is not the one of the source**; it is self-contained and uses only facts of M02, M03 and M08.

**Theorem.** Let `0 < s < d`. There is a constant `C_{s,d}` such that for every lattice `Λ` of `ℝ^d`
`ℰ_{s,Λ}(n) = meanConst Λ s · n² + C_{s,d} |Λ|^{-s/d} n^{1+s/d} + o(n^{1+s/d})`.

Idea. (A) Repeating a configuration periodically gives the existence of the limit for each lattice. (B) The same construction shows that the constant is the same for commensurable lattices, so for all rational ones. (C) A linear map near the identity changes the energy per point by little, uniformly, because the energy is a sum of a short range part and a long range part, both nonnegative and both monotone in the lengths. (D) Rational lattices are dense.

## Notation
`V = |Λ|`; `κ = 2π^{d/2}/(Γ(s/2)(d-s))`, `M_Λ = κ/V = meanConst Λ s`; `F_Λ = periodicRiesz Λ s`; `Z_Λ = F_Λ - M_Λ`. For `ω = (x_1,…,x_n)`, different modulo `Λ`:
`E_Λ(ω) = ∑_{k≠j} F_Λ(x_k-x_j)`, `G_Λ(ω) = E_Λ(ω) - M_Λ n(n-1) = ∑_{k≠j} Z_Λ(x_k-x_j)`, `g_Λ(n) = inf_ω G_Λ(ω) = ℰ_Λ(n) - M_Λ n(n-1)`.
As `n = o(n^{1+s/d})`, `HasSecondOrderTerm Λ s C` is equivalent to `g_Λ(n)/n^{1+s/d} → C V^{-s/d}`.
`near(r) = ∫_1^∞ e^{-r²t} t^{s/2-1} dt/Γ(s/2)` and `far(r) = ∫_0^1 (π/t)^{d/2} e^{-π²r²/t} t^{s/2-1} dt/Γ(s/2)`: both nonnegative and nonincreasing in `r > 0`.

## Step 0. Two identities (`Rescaling.lean`)
For `Re z > d`, `F_{z,Λ}(x) - M_{Λ,z} = ζ_Λ(z;x) = ∑_{v∈Λ}|x+v|^{-z}` (`periodicRiesz_eq_epsteinHurwitz_add`), and both sides of each identity below are holomorphic in `z ∈ ℂ \ {d}`, which is connected. So it is enough to check them for `Re z > d`, where they are identities of absolutely convergent sums.
* (0.1) `Z_{cΛ}(cx) = c^{-s} Z_Λ(x)` for `c > 0`, `x ∉ Λ`. Also `ζ_{cΛ}(s) = c^{-s} ζ_Λ(s)` (`epsteinZeta_eq_tsum`, `differentiableOn_epsteinZeta`).
* (0.2) Let `Λ' ⊆ Λ` be lattices and `ρ_1,…,ρ_N ∈ Λ` representatives of `Λ/Λ'`. Then `V' = N V` and `F_Λ(x) = ∑_i F_{Λ'}(x + ρ_i)` for `x ∉ Λ`: for `Z` by regrouping the sum over `Λ`, and `M_Λ = N M_{Λ'}`.

Consequence of (0.1): `G_{cΛ}(cω) = c^{-s}G_Λ(ω)`, `g_{cΛ}(n) = c^{-s} g_Λ(n)`, so `HasSecondOrderTerm Λ s C ⇔ HasSecondOrderTerm (cΛ) s C`.

## Step A. Tiling (`Tiling.lean`)
**A1.** With `Λ' ⊆ Λ`, `ρ` as in (0.2): `ℰ_{Λ'}(nN) ≤ N ℰ_Λ(n) + n E_{Λ'}(ρ)`.
Take `ω` admissible for `Λ` and the `nN` points `x_j + ρ_i`; they are different modulo `Λ'` (if `x_j + ρ_i - x_k - ρ_l ∈ Λ'` then `x_j - x_k ∈ Λ`, `j = k`, and then `i = l`). For `j ≠ k`, by (0.2) and the periodicity of `F_Λ`,
`∑_{i,l}F_{Λ'}(x_j-x_k+ρ_i-ρ_l) = ∑_l F_Λ(x_j-x_k-ρ_l) = N F_Λ(x_j-x_k)`. The pairs with `j = k` give `n E_{Λ'}(ρ)`. So the energy is `N E_Λ(ω) + n E_{Λ'}(ρ)`; take the infimum over `ω`.

**A2.** For each `Λ` there is `C` with `HasSecondOrderTerm Λ s C`. Put `a(n) = g_Λ(n)/n^{1+s/d}`.
A1 for `Λ ⊆ m⁻¹Λ`, `N = m^d`, with `E_Λ(ρ) = N[(m^s-1)ζ_Λ(s) + (N-1)M_Λ]` (`exists_energy_division_points`), and `ℰ_{m⁻¹Λ}(n) = m^s g_Λ(n) + m^d M_Λ n(n-1)` by (0.1), gives
`g_Λ(nm^d) ≤ m^{d+s} g_Λ(n) + n m^d (m^s-1) ζ_Λ(s)`
(the terms with `M_Λ`: `N·N·n(n-1) + nN(N-1) = nN(nN-1)`). Divide by `(nm^d)^{1+s/d} = n^{1+s/d}m^{d+s}`: `a(nm^d) ≤ a(n) + |ζ_Λ(s)| n^{-s/d}` for all `m ≥ 1`.
Between: `ℰ(n)/(n(n-1))` is nondecreasing (`minEnergy_div_mono`), so `g(n)/(n(n-1))` is too, as `M_Λ` is a constant. Fix `n_0 ≥ 2`; for `n ≥ n_0` let `T = n_0m^d ≥ n > n_0(m-1)^d`. Then `T/n → 1` as `n → ∞`, and
`a(n) ≤ [n(n-1)n^{-1-s/d}]/[T(T-1)T^{-1-s/d}]·a(T)`, where the factor is positive and tends to `1`. Hence `limsup a ≤ a(n_0) + |ζ_Λ(s)|n_0^{-s/d}` for every `n_0`, and `limsup a ≤ liminf a`.
`a` is bounded below: see C6 (it uses only C1, C3, C5 and the scaling; `Stability.lean` comes before `Tiling.lean`). (Also bounded above, by the inequality just proved.) So `a` converges.

**A3.** If `Λ' ⊆ Λ` have constants `C'`, `C`, then `C' ≤ C`. By A1, `ℰ_{Λ'}(nN) ≤ Nℰ_Λ(n) + O(n)`. As `N²M_{Λ'} = N M_Λ`, the terms in `n²` cancel, and dividing by `n^{1+s/d}`: `C'(NV)^{-s/d}N^{1+s/d} ≤ N C V^{-s/d}`, that is `C' ≤ C`.

**A4.** If `Λ' ⊆ Λ` then `C' = C`: there is `N ≥ 1` with `NΛ ⊆ Λ' ⊆ Λ`, and `NΛ` has the constant `C` by (0.1), so `C ≤ C'` by A3.

## Step C. Stability (`Stability.lean`)
**C1. Decomposition.** `F_Λ(x) = ∑_{v∈Λ}near(|x+v|) + V⁻¹∑_{0≠w∈Λ*}cos(2π⟨x,w⟩)far(|w|)`. Let
`N_Λ(ω) = ∑_{k≠j}∑_v near(|x_k-x_j+v|) ≥ 0`, `Φ_Λ(ω) = V⁻¹∑_{w≠0}far(|w|)|∑_j e(⟨x_j,w⟩)|² ≥ 0`, `b_Λ = V⁻¹∑_{w≠0}far(|w|)`. The terms `k = j` of `Φ_Λ` give `n b_Λ`, so
`G_Λ(ω) = N_Λ(ω) + Φ_Λ(ω) - n b_Λ - κ n(n-1)/V`.

**C2. Pointwise bound.** There is `K = K(s) ≥ 0` with `near(r/λ) ≤ λ^s near(r) + K(λ²-1) near(r/2)` for `r > 0`, `1 ≤ λ ≤ √2`.
`t = λ²u`: `near(r/λ) = λ^s∫_{λ^{-2}}^∞ e^{-r²u}u^{s/2-1}du/Γ(s/2)`. On `[λ^{-2},1] ⊆ [1/2,1]` the integrand is `≤ c₁e^{-r²/2}`, and the length is `≤ λ²-1`. On the other side `t = 4u`: `near(r/2) = 2^s∫_{1/4}^∞ e^{-r²u}u^{s/2-1}du/Γ(s/2) ≥ c₂ e^{-r²/2}` with `c₂ > 0`, from `u ∈ [1/4,1/2]`.

**C3. Lower bound and the half scale.** By C1, `G_Λ(ω) ≥ N_Λ(ω) - n b_Λ - κn²/V ≥ -n b_Λ - κn²/V`. For `Λ/2`, `ω/2`, with (0.1):
`H(ω) := ∑_{k≠j}∑_v near(|x_k-x_j+v|/2) = N_{Λ/2}(ω/2) ≤ 2^sG_Λ(ω) + n b_{Λ/2} + 2^dκn²/V`.

**C4. Deformation.** Let `Λ' = AΛ` with `A` linear and invertible, `|x|/λ ≤ |Ax| ≤ |x|`, `1 ≤ λ ≤ √2`, and let `μ ≥ λ^s`, `μ ≥ V/V'`. Then
`G_{Λ'}(Aω) ≤ μ(G_Λ(ω) + n b_Λ + κn(n-1)/V) + K(λ²-1)(2^sG_Λ(ω) + n b_{Λ/2} + 2^dκn²/V) - n b_{Λ'} - κn(n-1)/V'`.
Near part: `near` decreases, so `near(|Ax|) ≤ near(|x|/λ)`; use C2, so `N_{Λ'}(Aω) ≤ λ^sN_Λ(ω) + K(λ²-1)H(ω)`. Far part: `w' ↦ A^Tw'` is a bijection of `Λ'*` onto `Λ*`, `⟨Ax,w'⟩ = ⟨x,A^Tw'⟩` and `|A^Tw'| ≤ |w'|`; so `far(|w'|) ≤ far(|A^Tw'|)`, the exponential sums are the same, and `Φ_{Λ'}(Aω) ≤ (V/V')Φ_Λ(ω)`. Finally `N_Λ + Φ_Λ = G_Λ + n b_Λ + κn(n-1)/V` and both are `≥ 0`.

**C5.** `b_{cΛ} → b_∞ := 1/Γ(s/2+1)` as `c → ∞`. By the definition of `epsteinZeta`, `b_Λ = ζ_Λ(s) - ∑_{v≠0}near(|v|) + 1/Γ(s/2+1) + κ/V`. For `cΛ`: `ζ_{cΛ}(s) = c^{-s}ζ_Λ(s) → 0`, `κ/(c^dV) → 0`, and `∑_{v≠0}near(c|v|) → 0` by dominated convergence (`near(cr) ≤ near(r)` for `c ≥ 1`, `near(cr) ≤ (cr)^{-s}`).

**C6. In the limit.** Let `Λ' = AΛ` as in C4, with constants `C`, `C'`, and `v = V/V'`. Apply C4 to `c_nΛ`, `c_nΛ'`, `c_n = (n/V)^{1/d}` (so `|c_nΛ| = n`), take the infimum over `ω` (the coefficient of `G_Λ(ω)` is positive), divide by `n` and let `n → ∞`. As `g_{c_nΛ}(n)/n = (V/n)^{s/d}g_Λ(n)/n → C` and `g_{c_nΛ'}(n)/n → V^{s/d}C'V'^{-s/d} = v^{s/d}C'`:
`v^{s/d}C' ≤ μ(C + b_∞ + κ) + K(λ²-1)(2^sC + b_∞ + 2^dκ) - b_∞ - κv`.
C3 for `c_nΛ` is the lower bound needed in A2: `g_Λ(n)/n^{1+s/d} = V^{-s/d}g_{c_nΛ}(n)/n ≥ -V^{-s/d}(b_{c_nΛ} + κ)`, bounded.

**C7.** Let `A_q` be maps as in C4 from `Λ_q` onto `Λ'_q`, with `λ_q → 1` and `V_q/V'_q → 1`; let all the `Λ_q` have the constant `C` and all the `Λ'_q` the constant `C'`. Then `C' ≤ C`: let `q → ∞` in C6 with `μ = max(λ_q^s, V_q/V'_q)`; the right side tends to `C`, the left side to `C'`.

**In Lean** (`StabilityLimit.lean`): C5 is `tendsto_farMeanSmul`, C6 `exists_excess_le` (for `n` points, with the lattices `n^{1/d}Λ`, of covolume `nV`) and `exists_limit_le`, C7 `HasSecondOrderTerm.le_of_near`, A2 `exists_hasSecondOrderTerm`.

## Step D. All lattices (`SecondOrder.lean`)
Let `C` be the constant of `ℤ^d` (A2); this is the definition of `C_{s,d}` (`secondOrderConst d s`). Let `Λ = Bℤ^d` with constant `C_Λ`. For `q ≥ 1` let `B_q = q⁻¹⌊qB⌋` (entrywise), `B_q → B`, invertible for large `q`. `qB_qℤ^d ⊆ ℤ^d`, so `Λ_q = B_qℤ^d` has the constant `C` by A4 and (0.1).
`L_q = B_qB⁻¹ → 1` maps `Λ` onto `Λ_q`. `A_q = L_q/‖L_q‖` satisfies `|x|/λ_q ≤ |A_qx| ≤ |x|` with `λ_q = ‖L_q‖‖L_q⁻¹‖ → 1`; its image `Λ_q/‖L_q‖` has the constant `C` by (0.1), and the covolumes converge. C7 gives `C ≤ C_Λ`. The same with `L_q⁻¹`, from `Λ_q` onto `Λ`, gives `C_Λ ≤ C`. In Lean the estimate is `|Lx - x| ≤ δ|x|`, and `λ = (1+δ)/(1-δ)`.

## Statements (scaffold)
`secondOrderConst d s = lim (ℰ_{ℤ^d}(n) - meanConst n²)/n^{1+s/d}` (`limUnder`; it is the constant of `ℤ^d`, whose covolume is `1`).
`hasSecondOrderTerm (b) (hs : 0 < s) (hsd : s < d) : HasSecondOrderTerm (latticeOf b) s (secondOrderConst d s)`.
`secondOrderTerm_le_contEnergy`, `secondOrderTerm_le_constA`, `secondOrderTerm_le_epsteinZeta`, `secondOrderTerm_neg`: as before, for `secondOrderConst d s`, without hypothesis. The conditional versions become `HasSecondOrderTerm.le_contEnergy`, etc.
`HasSecondOrderTerm.eq_secondOrderConst`: if (2) holds for a lattice with the constant `C`, then `C = C_{s,d}`.

Review: an independent agent checked the statements and every step of this proof before the implementation (25 Dec 2026) and found no mathematical error; bound C2 was also tested numerically.
