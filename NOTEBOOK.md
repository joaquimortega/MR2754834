# Notebook: Some spectral properties of the canonical solution operator to ∂̄ on weighted Fock spaces (MR2754834)

O. Constantin, J. Ortega-Cerdà, J. Math. Anal. Appl. 377 (2011), 353–361. The PDF is authoritative; the TeX file (arXiv:1007.1082v1) agrees with it in all formulas and statements (only the grant number differs). The numbers of section 1 are used in the list of changes of the corrected version (`fixed/`). [mmoc] is the paper of Marco, Massaneda and Ortega-Cerdà and [jj] the one of Marzo and Ortega-Cerdà; their formalizations (MR2006561, MR2538941) are copied in `MarcoMassanedaOrtega/` and `WeightedFock/`.

## 1. Errors and gaps in the paper
None of them affects the main results (Theorems 3, 4, 5 and 8), which are right as stated.
1. **Theorem 2 (Hörmander), the constant.** The paper does not fix the normalization of `Δ`. If it is the standard Laplacian `∂²/∂x²+∂²/∂y²`, the constant is `2`, not `1`, and `2` is sharp: for `φ = |z|²` and `f = 1` the solution of minimal norm is `u = z̄`, `∫|z|²e^{-2|z|²} = π/4`, while `∫e^{-2|z|²}/Δφ = π/8`. (With `Δ = 2∂∂̄` the constant is `1`.) The paper uses the theorem only up to constants. The paper asserts a solution also when the right side is infinite; this is not used, and the formalized statement assumes that it is finite.
2. **Lemma 4, second part (false as printed).** The upper exponent `2-δ` must be `1/δ`: for `φ = |z|^{12}` one has `d_φ(0,ζ) ≃ |ζ|^6` and `|ζ|/ρ(0) ≃ |ζ|`. The same misprint is in [mmoc] and [jj]. Only the existence of some power is used.
3. **Formula (6).** The factor `e^{-2φ}` is missing in the second integral.
4. **Formula (5), the use of the reproducing formula (small gap).** To compute `P(ḡk_λ)` one would test with all `h ∈ F²_φ`, but `gh` need not be in `F²_φ`. It is enough to test with `h = k_ζ`, for which `gk_ζ ∈ F²_φ` by the assumption on `g`, because these functions span a dense subspace.
5. **"`N` coincides with the big Hankel operator" (beginning of Section 3).** `N` and the Hankel operator are defined on different domains when they are not bounded. The precise statement that is proved: a bounded operator `T` on `F²_φ` extends `H_ḡ` if and only if `Tf` is the canonical solution of `∂̄u = conj(g')f` for all `f ∈ F²_φ`; for `g = z` this is the claim.
6. **End of the proof of Theorem 3.** `|g'(λ)ρ(λ)|` must be squared, and `M` is a bound of the norm, not of its square.
7. **Remark after Theorem 3 (false as printed in two points).** (a) The degree can be larger than the order of decay `γ` of `ρ`: for `φ = |z|²`, `ρ` is constant (`γ = 0`), and `g = z` has degree 1. The right bound is `deg g ≤ γ+1`. (b) "`ρ` has to be bounded" fails if `g` is constant, for instance for `φ = |z|`, where `ρ` is unbounded.
8. **Proof of Theorem 4.** It uses `B = sup ρ < ∞`, which fails for constant `g` by 7(b). It is enough that `ρ` is Lipschitz with constant 1: `D(λ,αρ(λ)) ⊂ {|z| > R}` for `α ≤ 1/4` and `|λ| > 2R+ρ(0)`.
9. **Proof of Theorem 4, slips.** `‖H_ḡf‖² ≤ ‖M_{g'ρ}f‖²` holds up to a constant; the bounded sequence is `f_{n_k}-f`.
10. **Inequality (8).** The interpolation is between the maps `T ↦ (Tk_λ)_λ` for `S²` and `S^∞`, with values in vector-valued `L^p` spaces; the paper does not say it. See section 4 for a direct proof.
11. **Proof of Theorem 5.** `M_{b'ρ}` is `M_{g'ρ}`.
12. **Theorem 7 (Russo).** The measure space must be σ-finite, or the statement needs another meaning of measurability for the product.
13. **Proof of Theorem 8.** `‖C‖^p = ∫ρ^{p-2}` is `≲`. The estimates end with "Proposition 1 and Lemma 5": Lemma 5 is for `dμ`, and it is applied to `ρ⁻²dm`, which by Proposition 1 is comparable to `Δφ̃ dm`. In the estimate of `∫|C(z,ζ)|^{p'}dm(z)` the last display has `dm(z)/ρ²(ζ)`; one more exchange of `ρ(ζ)` and `ρ(z)` (Lemmas 3 and 4) is needed before Lemma 5.
14. **Proof of Theorem 8, boundedness.** `U*NU` is treated as a bounded operator before it is known that `N` is bounded. It is, since `∫ρ^{p-2} < ∞` and `ρ` Lipschitz imply that `ρ` is bounded. In the formalization this is not needed either: Russo's theorem gives a bounded operator `S` with kernel `C`, and `U⁻¹SU f` is a solution in `L²(e^{-2φ})` given by the kernel `C`, hence the canonical one by Theorem 6.
15. **"A subharmonicity argument shows" (proof of Theorem 5).** One needs that the discs `D^{1/2}(λ)` leave every compact set, which is again `ρ(λ) ≤ ρ(0)+|λ|`.
16. **Misprints.** `dA` for `dm` in the introduction; "doubling measure.We"; `λ ∈ 𝔻` for `λ ∈ ℂ` (definition of `k_λ`); `|ρ(ζ)|^{p-2}`; "Bergmam".

## 2. Changes with respect to the paper
- **Domains.** `L²(e^{-2φ})` is the space of classes `Lp ℂ 2` for the measure `e^{-2φ}dm`, and `F²_φ` is the subspace of the classes of entire functions. "`N` belongs to `S^p`" is: there is a bounded operator `T` in `S^p` such that `Tf` is the canonical solution of `∂̄u = f` for all `f`. Since the canonical solution is unique, so is `T`.
- **`S^p`** is defined with the singular numbers `inf{‖T-R‖ : rank R ≤ n}`; `memSchatten_iff_eigenvalues` proves that this is the definition of the paper.
- **Regularity of `φ`.** `φ` is continuous. A subharmonic function whose Laplacian is a doubling measure is equal a.e. to a continuous one.
- **Theorem 3, sufficiency.** The bounded extension is constructed on all of `F²_φ` at once, as the canonical solution of `∂̄u = conj(g')f`, and not first on the span of the kernels. The estimates are the same.
- **Theorem 4, truncation.** The images of the normal family are shown to be a Cauchy sequence, so Fatou's lemma is not needed.
- **Inequality (8)** and **Theorem 7**: section 4.
- **Lemma 5** is also stated for `ρ⁻²dm`, the form that Section 4 uses.
- **Hankel operators and `N`** (entry 5). To pass from the kernels `k_λ` to all `f ∈ F²_φ`, both sides of the weak equation `∂̄u = conj(g')f`, for a fixed test function, are continuous linear functionals of `f`; they agree on a dense subspace.
- **The step "`‖Tf‖ ≤ C‖Sf‖` and `S ∈ S^p` imply `T ∈ S^p`"** compares the singular numbers of `T` and `S`. The paper uses the criterion of Gohberg and Krein; the criterion is also proved (`memSchatten_iff_forall_hilbertBasis`), but this step does not need it.
- **Theorem 2** is proved by duality for smooth `φ` with `Δφ ≥ 0`, with the integral of `|f|²e^{-2φ}/Δφ` in `[0,∞]` (so `f = 0` a.e. where `Δφ = 0`).
- **"The operator cannot be Hilbert–Schmidt for nonconstant symbols"**: the step that the paper does not write is that an entire function in `L²(dm)` is zero.
- Theorem 5 is proved for the exponent `p ≥ 2` in the direction that gives the last claim, and the last claim is stated for all `0 < p ≤ 2`.

## 3. Quoted results that are proved here
All of them; no result of the literature is a hypothesis. Lemmas 1–6, Proposition 1, Theorems 1 and 6 and the criterion of compactness of [jj] come from the formalizations of [mmoc] and [jj]. Hörmander's theorem extends the one of AnalysisToolkit to `Δφ ≥ 0`. The Schmidt expansion, the approximation numbers and Montel's theorem are in Tau Ceti. The criterion of Gohberg and Krein, Russo's theorem and the comparison with the Bergman metric are proved here.

## 4. Simplifications and other proofs
- **Inequality (8) without interpolation.** If `T*T e_i = s_i² e_i`, then `‖Tk_λ‖² = Σ s_i²|⟨e_i,k_λ⟩|²`, and the weights `|⟨e_i,k_λ⟩|²` have sum 1. Jensen's inequality gives `‖Tk_λ‖^p ≤ Σ s_i^p|⟨e_i,k_λ⟩|²` for `p ≥ 2`. Integration against `dm/ρ²` with (3) gives (8). It is the same argument that the paper uses for the Toeplitz operator.
- **Russo's theorem.** The proof that is formalized is direct (we did not check whether it is known). Let `q = p'`, `a(x) = ∫|G(x,y)|^q dy`, `b(y) = ∫|G(x,y)|^q dx`. For `t > 0` split `G = G₁+G₂`, where `G₁` is `G` on the set in which `t|G|^{q-1}` is at least `a(x)` and `b(y)`. By Schur's test `G₁` gives an operator of norm at most `t`, so the number of singular numbers larger than `2t` is at most `‖G₂‖₂²/t²`. Integration in `t` gives `Σs_n^p ≤ (2^p p/(p-2))(∫a^{p-1}+∫b^{p-1})`.
- **Theorem 4, truncation (not used).** The truncated operator is Hilbert–Schmidt, because `∫_{|z|<R}|m|²K(z,z)e^{-2φ} < ∞`; this gives compactness without normal families.
- **Theorem 5, sufficiency (not used).** The criterion of Gohberg and Krein gives `M_{g'ρ} ∈ S^p` at once: `‖Me_i‖^p ≤ ∫|g'ρ|^p|e_i|²e^{-2φ}` by Jensen's inequality for every orthonormal basis, and the sum over `i` is at most `∫|g'ρ|^pK(z,z)e^{-2φ}`. The Toeplitz operator and the compactness of `M_{g'ρ}` are not needed.
- **Bergman metric.** For the lower bound take `f = (ζ-z)k_z/N` with `N = ‖(ζ-z)k_z‖`: then `|f'(z)|/√K(z,z) = 1/N` exactly, and only `N ≤ Cρ(z)` is needed. For the upper bound, estimate `f'(z)` by the mean value property applied to `f(ζ)/(ζ-z)`.
- **Example `|z|^m`.** Since an operator in `S^p` is bounded, the polynomial comes from the remark after Theorem 3 (entry 7), and both directions reduce to the integrability of a power of `|z|` at infinity.
- **Theorem 3, sufficiency (not used).** [jj, Proposition 1.4] with `p = 2` gives (6) at once.
