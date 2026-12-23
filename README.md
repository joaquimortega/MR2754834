# Formalization of Constantin–Ortega-Cerdà, *Some spectral properties of the canonical solution operator to ∂̄ on weighted Fock spaces* (2011)

A Lean 4 / Mathlib formalization of

> O. Constantin, J. Ortega-Cerdà, *Some spectral properties of the canonical solution operator to ∂̄ on weighted Fock spaces*, J. Math. Anal. Appl. **377** (2011), 353–361. MR2754834.

The formalization was directed by one of the authors (J. Ortega-Cerdà).

## What is proved

Let `φ` be a subharmonic function on `ℂ` whose Laplacian `μ = Δφ` is a doubling measure, and let `ρ(z)` be the radius with `μ(D(z, ρ(z))) = 1`. `F²_φ` is the space of the entire functions in `L²(e^{-2φ})`, `P` is the orthogonal
projection onto it, `k_λ` are the normalized reproducing kernels, and `N` is the canonical solution operator of `∂̄u = f` (the solution of minimal norm in `L²(e^{-2φ})`). For an entire function `g`, the Hankel operator `H_ḡ f = (I-P)(ḡf)` is
defined on the span of the `k_λ`. `S^p` is the Schatten class.

| Paper | Lean (namespace `FockHankel`) |
|---|---|
| **Theorem 8**: `N` is never Hilbert–Schmidt (nor in `S^p`, `p ≤ 2`); for `p > 2`, `N ∈ S^p` if and only if `∫ ρ^{p-2} dm < ∞` | `theorem8_not_memSchatten`, `theorem8` |
| The same for the restriction of `N` to `F²_φ` | `canonical_fockSpace_not_memSchatten`, `canonical_fockSpace_memSchatten_iff` |
| **Theorem 5**: for `p > 2`, `H_ḡ ∈ S^p` if and only if `g'ρ ∈ L^p(ρ⁻² dm)`; `H_ḡ ∈ S^p` with `p ≤ 2` only if `g` is constant | `theorem5`, `theorem5_hilbertSchmidt` |
| **Theorem 4**: `H_ḡ` is compact if and only if `\|g'\|ρ → 0` at infinity | `theorem4` |
| **Theorem 3**: `H_ḡ` is bounded if and only if `\|g'\|ρ` is bounded; comparison of the norms | `theorem3`, `theorem3_norm` |
| The remark after it, corrected: `g` is a polynomial of degree at most `γ+1` if `ρ(z) ≥ c\|z\|^{-γ}`; `ρ` is bounded if `g` is not constant | `IsHankelOperator.exists_polynomial`, `exists_polynomial_of_bounded`, `massRadius_bounded_of_bounded_hankel` |
| The Hankel operators and `N`: formulas (4) and (5), density of the kernels, the bounded extension is unique and `T f` is the canonical solution of `∂̄u = conj(g') f` | `isCanonicalSolution_iff_isHankelValue`, `isHankelValue_normKernel`, `IsHankelOperator.apply_normKernel`, `dense_span_normKernel`, `IsHankelOperator.unique`, `isHankelOperator_iff_isCanonicalSolution`, `isHankelOperator_id_iff`, `isSymbol_polynomial`, `exists_not_memLp_conj_mul` |
| **Inequality (8)**: `∫ ‖T k_λ‖^p ρ(λ)⁻² dm(λ) ≤ C ‖T‖^p_{S^p}`, `p ≥ 2` | `lintegral_norm_normKernel_rpow_le` |
| **Theorem 7** (Russo): integral operators in `S^p`, with an explicit constant in `exists_integralOperator_tsum_singularValue_rpow_le` | `theorem7` |
| `S^p`: the definition with the eigenvalues of `(T*T)^{1/2}`, and the criterion of Gohberg and Krein with orthonormal bases | `memSchatten_iff_eigenvalues`, `memSchatten_iff_forall_hilbertBasis` |
| **Theorem 2** (Hörmander), with the constant for the standard Laplacian | `theorem2` |
| **Lemmas 1–6**, the estimates (2) and (3), and the comparison with the Bergman metric (Lemma 4 corrected) | `lemma1`, …, `lemma6`, `massRadius_growth`, `bergmanMetric_comparable` |
| **Theorem 1**, **Proposition 1**, **Theorem 6** (estimates of the Bergman kernel and of the kernel of `N`, regularization of `φ`), compactness of `N` | `WeightedFock.theorem1_1_phiDist`, `WeightedFock.proposition2_9`, `WeightedFock.theorem1_2`, `WeightedFock.theorem1_3` |
| **Example** `φ = \|z\|^m`: `H_ḡ ∈ S^p` if and only if `g` is a polynomial of degree smaller than `m(p-2)/(2p)` | `memSchatten_hankel_rpow_iff` |

The definitions are in [`FockHankel/Defs.lean`](FockHankel/Defs.lean), [`WeightedFock/Defs.lean`](WeightedFock/Defs.lean) and [`MarcoMassanedaOrtega/Defs.lean`](MarcoMassanedaOrtega/Defs.lean). "`N ∈ S^p`" means that there is a
bounded operator `T` in `S^p` such that `T f` is the canonical solution for every `f`; such a `T` is unique. `φ` is assumed continuous, and `Δφ = μ` is understood in the sense of distributions; a subharmonic function with doubling Laplacian
is continuous, so this is no restriction.

**No hypotheses from the literature.** The results on Bergman kernels and on the canonical solution operator of J. Marzo and J. Ortega-Cerdà (J. Geom. Anal. 19 (2009)) and those of N. Marco, X. Massaneda and J. Ortega-Cerdà
(Geom. Funct. Anal. 13 (2003)) were formalized before ([MR2538941](https://github.com/joaquimortega/MR2538941), MR2006561); the files are copied in `WeightedFock/` and `MarcoMassanedaOrtega/` (see the `VENDORED` files there).

**Not formalized**: the results on other classes of weights and in several variables that the introduction quotes for comparison.

## What the formalization found

Theorems 3, 4, 5 and 8 are correct. [`NOTEBOOK.md`](NOTEBOOK.md) has 16 entries on errors and gaps; the main ones:

- **Theorem 2** (1): with the standard Laplacian the constant is `2`, not `1`.
- **Lemma 4** (2): the upper exponent `2-δ` is false; `1/δ` is right.
- **Remark after Theorem 3** (7): the degree of `g` can be larger than the order of decay of `ρ`, and `ρ` need not be bounded if `g` is constant; the proof of Theorem 4 uses the second point (8), and is repaired.

It contains also a direct proof of Russo's theorem and a proof of (8) without interpolation; we did not check whether they are known. A corrected version of the paper is [`fixed/canonical_schatten_fixed.pdf`](fixed/canonical_schatten_fixed.pdf).

## Status

**No `sorry`.** The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. 41 theorems are accepted by
[comparator](https://github.com/leanprover/comparator) against the self-contained file [`FockHankelChallenge.lean`](FockHankelChallenge.lean)
(see [`comparator/README.md`](comparator/README.md)). The library (4343 lines, 11 files, and 15525 lines of copied files) builds without warnings with the Mathlib standard linter set;
see [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893`, and the library `AnalysisToolkit` `v0.3.0` (private repository
`joaquimortega/AnalysisToolkit`, which fixes the versions of the other two).

```sh
lake exe cache get
lake build FockHankel
```

## Repository

| Path | Content |
|---|---|
| `FockHankel/` | the formalization, one file per module (table in `blueprint/README.md`) |
| `WeightedFock/`, `MarcoMassanedaOrtega/` | files copied from earlier formalizations |
| `FockHankelChallenge.lean`, `FockHankelSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | one detailed proof document per module, guides, quality pass |
| `reviews/` | independent reviews of the statements and proofs before the implementation |
| `NOTEBOOK.md` | errors, gaps, changes and simplifications |
| `fixed/` | the corrected paper (the TeX and the version with changes in red are kept locally) |

Made with Claude Code: design by Claude Opus 5.6, independent reviews by agents, implementation by Claude Sonnet 5.6. License: Apache-2.0.
