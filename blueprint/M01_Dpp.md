# M01 — Projection kernels and determinantal processes
Files `Dpp/Projection.lean`, `Dpp/Process.lean`. Paper: Section 1.2, Definition 1, Proposition 1. `X` is any measurable space; `μ` is σ-finite in `Process`, arbitrary in `Projection`.

## `Projection.lean`
Write `K_x = K(x, ·) ∈ L²(μ)` (field `memLp`). Hermitian + idempotent give, for all `x, y`,
(a) `K(x,y) = ∫ K(x,z) K(z,y) dμ(z) = ∫ K_x conj(K_y) dμ`.
* `apply_self_nonneg`: `x = y` in (a): `K(x,x) = ∫ |K_x|² ≥ 0`, real.
* `norm_sq_le`: Cauchy–Schwarz in `L²` for (a). In Lean: put `k x := (hK.memLp x).toLp`, `⟪k y, k x⟫ = K x y` (`L2.inner_def`, `MemLp.coeFn_toLp`), then `norm_inner_le_norm` and `inner_self_eq_norm_sq`.
* `exists_orthonormal`. Notation: `k' x ∈ L²(μ)` is the class of `K(·,x) = conj K(x,·)`, and `H ⊆ L²(μ)` is the span of the `k' x`, `x ∈ X` (the only definition of `H`; read it so below).
  1. For `h ∈ L²` put `(Ph)(x) = ⟪k' x, h⟫ = ∫ K(x,z) h(z) dμ(z)`, where `k' x = conj(k x)`, i.e. the class of `z ↦ K(z,x)`. Work with `k' x` (class of `K(·,x)`), so that `⟪k' x, k' y⟫ = ∫ conj K(z,x) K(z,y) = ∫ K(x,z)K(z,y) = K(x,y)`.
     For `h` in the span `H` of the `k' y`, the function `x ↦ ⟪k' x, h⟫` is a representative of `h`: for `h = k' y` it is `K(·,y)`, then linearity.
  2. If `e_1, …, e_m ∈ H` are orthonormal, then for every `x`, Bessel's inequality gives `∑_i |⟪k' x, e_i⟫|² ≤ ‖k' x‖² = K(x,x)`. Integrate: the left side is `∑_i ∫ |e_i|² = m`, by 1; the right side is `n`. So `m ≤ n`. (`Orthonormal.sum_inner_products_le`.)
  3. Therefore `H` has finite dimension `m ≤ n` (otherwise Gram–Schmidt gives `n + 1` orthonormal vectors in `H`: take a finite-dimensional subspace of dimension `n+1`, `exists_finset_linearIndependent_of_le_rank` in `H`, then `InnerProductSpace.gramSchmidtNormed_orthonormal`).
  4. Let `e_1, …, e_m` be an orthonormal basis of `H` and `φ_i(x) := ⟪k' x, e_i⟫`, a representative of `e_i` which is defined at every point. As `k' x ∈ H`, `K(x,y) = ⟪k' x, k' y⟫ = ∑_i ⟪k' x, e_i⟫⟪e_i, k' y⟫ = ∑_i φ_i(x) conj φ_i(y)` at every point.
     `φ_i` is measurable: `e_i` is a finite combination of the `k' y`, so `φ_i` is a finite combination of the functions `K(·,y)`, each measurable (`measurable.of_uncurry_right`).
  5. Trace: `n = ∫ K(x,x) dμ = ∑_i ∫ |φ_i|² = m`. Reindex to `Fin n`.
* `isProjectionKernel_of_orthonormal`: `memLp`: finite combination of `conj φ_i`; Hermitian: clear; idempotent: `∫ K(x,z)K(z,y) = ∑_{i,j} φ_i(x) conj φ_j(y) ∫ conj φ_i(z) φ_j(z) = ∑_i φ_i(x) conj φ_i(y)`. Trace `∑_i ∫ |φ_i|² = n`.

## `Process.lean`
Tau Ceti: `TauCeti.determinantalEnsemble μ φ` (density `|det φ_i(x_j)|²/n!`), `determinantalDensity_eq_re_det_finiteRankKernel_div_factorial`, `isProbabilityMeasure_determinantalEnsemble`, `ae_injective_determinantalEnsemble`,
`lintegral_sum_embedding_comp_determinantalEnsemble`, `integrable_comp_determinantalEnsemble`, `integral_sum_embedding_comp_determinantalEnsemble`, `re_det_submatrix_finiteRankKernel_fin_two`.
1. **Bridge**: `dppMeasure μ (finiteRankKernel φ) n = determinantalEnsemble μ φ`: unfold, `withDensity` congruence with the first lemma above. With `exists_orthonormal`, every `K` is `finiteRankKernel φ`.
2. `isProbabilityMeasure_dppMeasure`, `ae_injective_dppMeasure`: transport.
3. `lintegral_prod_card_dppMeasure`: `∏_i 𝒳(D_i) = ∏_i ∑_j 𝟙_{D_i}(x_j) = ∑_{a : Fin k → Fin n} ∏_i 𝟙_{D_i}(x_{a i})`; the terms with `a` not injective vanish because the `D_i` are disjoint. So it is the sum over the embeddings `Fin k ↪ Fin n` of
   `f(x ∘ a)`, `f(y) = ∏_i 𝟙_{D_i}(y_i)`, and `lintegral_sum_embedding_comp_determinantalEnsemble` gives `∫ f det K dμ^k`.
4. `proposition1`: `∑_{i ≠ j} f(x_i,x_j)` is the sum over the embeddings `a : Fin 2 ↪ Fin n` (`Function.Embedding.twoEmbeddingEquiv`) of `f(x_{a 0}, x_{a 1})`. Apply 3's lemma with `k = 2` and `det = K(x,x)K(y,y) - |K(x,y)|²`; pass from `Fin 2 → X` to `X × X`
   with `measurePreserving_piFinTwo`. This is the computation of [4, (1.2.2)].
5. `proposition1_real`: same with the Bochner form; integrability of each term from `integrable_comp_determinantalEnsemble`, whose hypothesis is the integrability of `det · f`, which is `hf` transported to `Fin 2 → X`.

## Verified snippets
`blueprint/snippets/prop1.lean` (by the referee) has a complete proof of the identity of `proposition1_real` for `finiteRankKernel φ`, with the sum over `Fin 2 ↪ Fin n`. Missing there: the reindexing of that sum as `∑ i, ∑ j with j ≠ i`
(a pair `(i,j)`, `j ≠ i`, is an embedding of `Fin 2`: `Finset.sum_sigma'`/`Finset.sum_bij'` with `![i,j]`; or `Function.Embedding` and `finTwoArrowEquiv`; `Finset.offDiag`).

## Implementation notes
* `Projection.lean`: `∫ ‖f‖² = ‖f‖²` for `f ∈ L²` is `MeasureTheory.Lp.integral_norm_sq_eq_norm_sq` of Tau Ceti. Nothing is assumed on `μ`.
* `Process.lean`: the reindexing of `∑ i, ∑ j with j ≠ i` as a sum over `Fin 2 ↪ Fin n` (missing in the snippet) is the private lemma `sum_sum_ne_eq_sum_embedding`, proved with `Function.Embedding.twoEmbeddingEquiv`.
