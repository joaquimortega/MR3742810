# Blueprint: expected Riesz energy of some determinantal processes on flat tori (MR3742810)

J. Marzo, J. Ortega-Cerdà, *Expected Riesz energy of some determinantal processes on flat tori*, Constr. Approx. 47 (2018), 75–88. The PDF in `literature/` is authoritative.

| Document | Lean files (`PeriodicRiesz/`) | Paper | Depends on |
|---|---|---|---|
| `M01_Dpp.md` | `Dpp/Projection`, `Dpp/Process` | Definition 1, Section 1.2, Proposition 1 | `Defs`, Tau Ceti |
| `M02_Potential.md` | `Potential/Lattice`, `Potential/Basic`, `Potential/Fourier` | Section 1.1, 1.2.1, formula before (3), computation in the proof of Theorem 1 | `Defs`, Tau Ceti |
| `M03_Epstein.md` | `Potential/Epstein` | Section 1.3, Remark 2 (Terras) | M02 |
| `M04_Expected.md` | `Energy/Expected`, `Energy/Examples` | (3), Theorem 1, Remark 1, Section 1.2.2 | M01, M02 |
| `M05_Asymptotic.md` | `Energy/RiemannSum`, `Energy/Asymptotic` | Definition 2, Proposition 2, (5) | M04 |
| `M06_Rearrangement.md` | `Rearrangement/OneDim`, `Rearrangement/Riesz` | Theorem 2 and the discussion after it | M05 (`RiemannSum`), Tau Ceti |
| `M07_Bessel.md` | `Special/BesselIntegral`, `Special/BallEnergy` | Proposition 3 | M02 (`Fourier`), M05 (`RiemannSum`), M06 |
| `M08_UpperBound.md` | `UpperBound` | Section 2.1, Remark 2 | all |
| `M09_SecondOrder.md` | `Potential/Rescaling`, `Energy/Stability`, `Energy/Tiling`, `Energy/StabilityLimit`, `Energy/SecondOrder` | formula (2), a theorem of Hardin, Saff, Simanek and Su | M02, M03, M08 |

Logical order of the paper: Proposition 1 (two-point intensity) + mean of `F` → formula (3) → Fourier coefficients of `F` → Theorem 1 → Riemann sums → Proposition 2 → rearrangement: the ball is the best domain → its energy with
Bessel functions (Proposition 3) → `C_{s,d} ≤ A_{s,d}`.

## Notation
* `Euc d = EuclideanSpace ℝ (Fin d)`. A lattice is `Λ : Submodule ℤ (Euc d)` with `[DiscreteTopology Λ] [IsZLattice ℝ Λ]`. When the torus is needed the lattice is `latticeOf b = span ℤ (range b)` for a basis `b` (the columns of `A`);
  instances for it are in Mathlib (`ZSpan`). `Ω = ZSpan.fundamentalDomain b`, `μ = torusMeasure b` (normalized), `|Λ| = ZLattice.covolume Λ`.
* `dualLattice Λ`: own definition, equal to `ZLattice.dual Λ` of Tau Ceti (`dualLattice_eq_dual`). Sums over `Λ^* \ {0}` are sums over the subtype `{w : dualLattice Λ // w ≠ 0}`.
* `nearTerm s r = ∫_1^∞ e^{-r²t} t^{s/2-1}/Γ(s/2) dt`, `farTerm d s r = ∫_0^1 (π/t)^{d/2} e^{-π²r²/t} t^{s/2-1}/Γ(s/2) dt`, `periodicRiesz Λ s x` = formula (1). `s : ℂ`; in the energies `s : ℝ` is coerced and the real part is taken.
  **Junk value**: for `Re s > 0`, `nearTerm s 0 = 0` in Lean (divergent integral), so `periodicRiesz Λ s` has a junk finite value on `Λ`. All the statements avoid `Λ`, use a.e. equality, or are true with the junk value.
  `1/Γ(s/2) = 0` at `s = 0, -2, …` holds in Lean, since `Γ = 0` there by convention.
* `meanConst Λ s = 2π^{d/2}|Λ|⁻¹/(Γ(s/2)(d-s))`, `fourierConst d s = π^{s-d/2}Γ((d-s)/2)/Γ(s/2)`, `sphereArea d = ω_{d-1}`, `constA d s = A_{s,d}`, `dualMeasure Λ = ν = |Λ| dx`, `contEnergy ν D t = I_ν^D(t)`.
* `κ : Finset (Euc d)` with `↑κ ⊆ dualLattice Λ` is the support of the function `κ_N : Λ^* → {0,1}`; `κ.card = t_N`.
