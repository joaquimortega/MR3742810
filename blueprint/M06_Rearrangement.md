# M06 — Riesz's rearrangement inequality
Files `Rearrangement/OneDim.lean`, `Rearrangement/Riesz.lean`. Paper: Theorem 2, quoted from [10, p. 87] (Lieb–Loss), and the discussion after it. We prove it: Steiner symmetrization, with the convergence theorem of Tau Ceti (`TauCeti/MeasureTheory/Measure/Lebesgue/Steiner/Convergence.lean`).

## `OneDim.lean`: `riesz_interval`
Write `a = |A|`, `β = |B|`, `ψ(y) = |A ∩ (y-c, y+c)|`. By Tonelli the left side is `∫_B ψ`. For `c ≤ 0` both sides are `0`.
*Infinite measures.* If `a = ∞`, `β < ∞`: left `≤ ∫_ℝ|B∩(x-c,x+c)|dx = 2cβ` = right. If `β = ∞`, `a < ∞`: same with the roles changed. If both are infinite the right side is `∞`.
*Finite measures.* For `t > 0` let `m(t) = |{ψ > t}|`, `T = min(a, 2c)` and `m*(t) = a + 2c - 2t` for `0 < t < T`, `m*(t) = 0` for `t ≥ T`.
1. `m*(t) = |{ψ* > t}|` for `ψ*(y) = |(-a/2,a/2) ∩ (y-c,y+c)| = min(a, 2c, (a/2 + c - |y|)⁺)`, whose level sets are centred intervals; so right side `= ∫_0^∞ min(β, m*(t))dt`. Left side `= ∫_0^∞|B∩{ψ>t}|dt ≤ ∫_0^∞ min(β, m(t))dt`. Also `ψ ≤ T`.
2. `∫_0^∞ m = ∫ψ = 2ca = ∫_0^∞ m*` (Tonelli; and `T(a+2c-T) = 2ca`).
3. `ψ` is `1`-Lipschitz (moving the interval by `δ` gains at most `δ` and loses at most `δ`) and tends to `0` at `±∞` (`a < ∞`). If `0 < t < t' < sup ψ`, then `m(t) - m(t') ≥ |{t < ψ < t'}| ≥ 2(t'-t)`: take `p` with `ψ(p) > t'`; to the left of `p` there is an interval `(y₀,y₁)` with `ψ(y₀) = t`,
   `ψ(y₁) = t'`, `t < ψ < t'` inside (`y₀` the last point before `p` with `ψ ≤ t`, `y₁` the first point after `y₀` with `ψ ≥ t'`), of length `≥ t'-t` by the Lipschitz property; the same on the right.
4. So `m - m*` is nonincreasing on `(0, sup ψ)`, and `m = 0 ≤ m*` on `[sup ψ, ∞)`. Therefore there is `t₀` with `m ≥ m*` on `(0,t₀)` and `m ≤ m*` on `(t₀,∞)`.
5. Claim `∫min(β,m) ≤ ∫min(β,m*)`. Let `t₁` be such that `m*(t) ≥ β` for `t < t₁` and `m*(t) ≤ β` for `t > t₁` (`m*` is nonincreasing). If `t₁ ≥ t₀`: `min(β,m) ≤ min(β,m*)` on both sides of `t₀`. If `t₁ < t₀`: on `(0,t₁)`, `min(β,m) ≤ β = min(β,m*)`;
   on `(t₁,∞)`, `min(β,m*) = m*` and `min(β,m) ≤ m`; so the difference is `≤ ∫_{t₁}^∞(m-m*) = -∫_0^{t₁}(m-m*) ≤ 0` by 2.
   *Simpler version, in `ℝ≥0∞`, preferred.* Let `t₀ = sup({0} ∪ {t : m*(t) < m(t)})`. If `m*(t₀) ≥ β`, then `m* ≥ β` on `(0,t₀)` and `m ≤ m*` on `(t₀,∞)`: `min(β,m) ≤ min(β,m*)` off `t₀`. If `m*(t₀) < β`, then `(m*-β)⁺ ≤ (m-β)⁺` off `t₀` (`m ≥ m*` before `t₀`; after `t₀` the left side is `0`);
   as `min(β,m) + (m-β)⁺ = m` and the same for `m*`, `∫m = ∫m* < ∞` gives the claim. No `t₁` nor signed differences.
   (All integrals are finite: `∫m = 2ca < ∞`.)

This proof is not in the paper nor in Lieb–Loss (they approximate by finite unions of intervals and slide them).

## `Riesz.lean`
* `interaction_le_steinerSymmetrization`. If `r ≤ 0` both sides are `0`. Let `r > 0`. In the coordinates `x = x' + σe`, `x' ∈ e^⊥` (`TauCeti.orthogonalLineEquiv`, measure preserving: `measurePreserving_orthogonalLineEquiv`), `|x-y| < r` iff `|σ-τ| < c(x',y')`, `c = √(r²-|x'-y'|²)` (never if `|x'-y'| ≥ r`). So
  `∫_A|B∩B(x,r)|dx = ∫∫_{(e^⊥)²}∫_{A_{x'}}|B_{y'}∩(σ-c,σ+c)|dσ dx'dy'`, and for the symmetrals the sections are the centred intervals of the same length (`lineSection_steinerSymmetrization`): apply `riesz_interval` for each `(x',y')`.
* `riesz_ball`. For `d = 0` the sets are `∅` or the point: direct. For `d ≥ 1` let `I(A,B)` be the left side and `V = |B(0,r)|`; `|I(A,B) - I(A',B')| ≤ V(|A∆A'| + |B∆B'|)`. The radius that Tau Ceti gives, `|B(0,ρ)| = |A|`, defines the same ball as `rA` (equal radii, or both balls empty). Given `ε > 0`: directions such that after `n` steps `|A_n ∆ B(0,r_A)| < ε` (`NullMeasurableSet.exists_tendsto_volume_iterateSteinerSymmetrization_symmDiff_ball`);
  then directions for `B_n`, after `k` more steps `|B_{n+k} ∆ B(0,r_B)| < ε`, while `|A_{n+k} ∆ B(0,r_A)| < ε` still (`antitone_volume_iterateSteinerSymmetrization_symmDiff_ball`; splice with `exists_iterateSteinerSymmetrization_add_eq`). As `I` does not decrease in each step, `I(A,B) ≤ I(A_{n+k},B_{n+k}) ≤ I(B(0,r_A),B(0,r_B)) + 2εV`.
* The statements use `rearrangement` of `Defs.lean`; `rearrangement_eq_schwarzRearrangement` (proved) identifies it with `TauCeti.schwarzRearrangement volume`, so the theorems of Tau Ceti apply. (With Tau Ceti's definition in the statements the comparator fails: its file is compiled without all of Mathlib and Lean finds another path of instances for `⨆`.)
* `theorem2`. Layer cake for values in `ℝ≥0∞` (`TauCeti.MeasureTheory.Integral.LayerCake`: `lintegral_mul_eq_lintegral_lintegral_measure_inter` or `lintegral_mul_eq_lintegral_setLIntegral_ofReal_le`, as in Tau Ceti's proof of the Hardy–Littlewood inequality) for `f`, `g` and `z ↦ H(|z|)`, and Tonelli: it is enough to compare, for `s, t, u`, the triple integrals of `{f>s}`, `{g>t}` and `C_u = {z : H(|z|) > u}`. As `H` is nonincreasing, `C_u` is `∅`, everything, or a ball, open or closed, centred at `0`: up to a null
  set an open ball; everything is the increasing union of the balls `B(0,k)`. `{f^*>s}` is the centred ball with the measure of `{f>s}`, or everything if that measure is infinite (`exists_setOf_lt_schwarzRearrangement_eq_ball`, `setOf_lt_schwarzRearrangement_eq_univ`). If `|{f>s}| = ∞` use `{f>s} ∩ B(0,k) ↑ {f>s}`, monotone convergence, and that the ball is contained in everything.
  If `C_u` is everything both sides are `|A||B|`. The case `d = 0` apart: `C_u` is `∅` or the point, `f^* = f`.
* `rearrangement_indicator_one`: proved. `volume_ball_rearrangement`: `EuclideanSpace.volume_ball`, `|B(0,r)| = r^d π^{d/2}/Γ(d/2+1) = r^d ω_{d-1}/d`.
* `contEnergy_le_ball`: `theorem2` with `f = g = 𝟙_D` and `H(r) = (ENNReal.ofReal r)^{-t}`, which is `∞` at `0` (`Real.rpow` gives `0^{-t} = 0`, which is not monotone; the diagonal is a null set). Pass to Bochner integrals: the energies are finite (`integrableOn_norm_sub_rpow` of `Energy/RiemannSum`, imported; the inequality of `lintegral`s is proved from `theorem2` in `blueprint/snippets/energy_ball.lean`; show the inequality with `integral_eq_lintegral_of_nonneg_ae` and `ENNReal.toReal_mono` with the finiteness of the right side only). `dualMeasure Λ` is a finite multiple of the Lebesgue measure.

## Implementation notes
Differences between the final proof and the text above.
* `riesz_interval`, finite measures: it is not shown that `ψ → 0` at `±∞`. The finiteness of `m(t)` (from `∫m < ∞`) already gives points with `ψ ≤ t` on both sides of `p`. The comparison is the "simpler version" of step 5
  (`setLIntegral_min_le`), and the crossing of step 4 is used in the form "`m*(t') < m(t')` and `t < t'` give `m*(t) ≤ m(t)`" (`volume_superlevel_overlap_crossing`). `ψ ≤ a` is all that is needed to bound the crossing set.
* The measurability and the integral of `x ↦ μ(S ∩ B(x, r))` are one pair of lemmas for every dimension, `measurable_measure_inter_ball` and `lintegral_measure_inter_ball` (public, in `OneDim.lean`).
* `riesz_ball`: no splicing. The second sequence of directions is applied to the symmetrals `A_n`, `B_n`, so `exists_iterateSteinerSymmetrization_add_eq` is not used.
* `theorem2`: the layer cakes are done one variable at a time. The balls `B(0,k)` enter only in `riesz_superlevel`, for superlevel sets of infinite measure; if `C_u` is everything, both sides are compared with `setLIntegral_const`.
  The case `d = 0` is contained in `radial_eq_univ_or_ae_eq_ball`.
* The equality of balls of the same volume, their inclusion, and `rearrangement_indicator_one` use `Measure.setOf_addHaar_ball_norm_lt_addHaar_ball` of Tau Ceti.
* `contEnergy_le_ball` does not use `blueprint/snippets/energy_ball.lean` as a file; the argument is in its proof.
