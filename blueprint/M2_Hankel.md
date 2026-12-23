# M2. Hankel operators with anti-analytic symbols
`fockSpace_eq_weightedBergmanSpace`: both conditions say that the class has an entire representative (`DifferentiableOn` on `⊤`). `completeSpace_fockSpace`: `isBergmanMeasure_fockMeasure` and the instance of Tau Ceti.
`inner_kernelVec`: the reproducing property (definition of `IsBergmanKernel`), `inner_toLp_fockMeasure`. `norm_kernelVec`: `memFock_normKernel`. K is unique (`existsUnique_isBergmanKernel`).

**dense_span_kernelVec.** If f ∈ F² is orthogonal to all k_w then its entire representative vanishes at every w, so f = 0; use `Submodule.topologicalClosure_eq_top_iff`.

**isSymbol_polynomial.** |k_w(z)| e^{-φ(z)} ≤ C ρ(z)⁻¹ exp(-d(z,w)^ε) (`norm_normKernel_le`), |z|^j ≤ 2^j(|z-w|^j + |w|^j), and `lemma5` for σ with k = 2j and k = 0 (exp(-2d^ε) ≤ exp(-d^ε)).

**IsHankelOperator.isSymbol.** ḡ k_w = T k_w + h a.e. with both terms in L²(ν).
**isHankelValue_iff.** Characterization of the orthogonal projection.

**(5) `apply_normKernel`.** Put v = ḡ k_w - conj g(w) k_w ∈ L²(ν). Claim: v ⟂ F². It is enough to test with k_λ (density, v ∈ L²): g k_λ ∈ F² because g is a symbol, so
⟨k_w, g k_λ⟩ = g(w) k_λ(w)/√K(w,w), that is ⟨k_λ, ḡ k_w⟩ = conj(g(w)) ⟨k_λ, k_w⟩. (One cannot test directly with h ∈ F²: g h may fail to be in F².)
Then T k_w - v = (T k_w - ḡ k_w) + conj g(w) k_w ∈ F² and T k_w - v ∈ (F²)ᗮ, so T k_w = v.

**isHankelOperator_iff_isCanonicalSolution.** (⇒) By (5) T k_w = (ḡ - conj g(w)) k_w, whose ∂̄ is conj(g') k_w (smooth function, so also weakly), it is in L² and orthogonal to F²: it is the canonical solution (`isCanonicalSolution_iff`).
The set of f ∈ F² such that T f is the canonical solution for conj(g') f is a closed subspace: linear, and if f_n → f then T f_n → T f in L²(ν), hence both sides converge in L¹ on compact sets (φ and g' are locally bounded) and the weak equation passes to the limit;
F²ᗮ is closed. It contains all k_w, so it is F² (density).
(⇐) g is a symbol, so ḡ k_w ∈ L²(ν), and it solves ∂̄u = conj(g') k_w. Then ḡ k_w - T k_w is in L²(ν) and has ∂̄ = 0 weakly: it is in F² (`IsWeakDbarSol.exists_differentiableOn_ae_eq`), and T k_w ⟂ F².

**isHankelOperator_id_iff.** g(z) = z is a symbol, g' = 1. **IsHankelOperator.isHankelValue.** T f is the canonical solution for conj(g') f and ḡ f ∈ L² is another solution: the same argument as (⇐).
Mind: conj(g(z)) f(z) for f only a class: work with the entire representative and transfer a.e. (ν and dm have the same null sets).
**dense_span_normKernel**: the same set (every k_w is `kernelVec`). **IsHankelOperator.unique**: `ContinuousLinearMap.ext_on` with the density and (5).
**isCanonicalSolution_iff_isHankelValue**: ḡf is a solution in L²(ν) of ∂̄u = conj(g')f. (⇒) ḡf - u is in L²(ν) with ∂̄ = 0 weakly, so it is in F²; u ⟂ F². (⇐) u = ḡf - h solves the equation, is in L² and ⟂ F². `IsHankelOperator.isHankelValue` and the (⇐) part of
`isHankelOperator_iff_isCanonicalSolution` (for f = k_w) are consequences.
**exists_not_memLp_conj_mul**: otherwise f ↦ z f maps F² into F² (|z f| = |z̄ f|) and is closed (evaluation at points is continuous), so bounded with norm M by the closed graph theorem; but ⟨k_w, z k_w⟩ = w (reproducing property) and ‖k_w‖ = 1 give |w| ≤ M for all w.
**isHankelValue_normKernel**: the claim about v in the proof of (5), which uses only that g is a symbol; `apply_normKernel` is a corollary (uniqueness of the decomposition).

## Implementation notes
All statements are proved as frozen. `isSymbol_polynomial` (hence `isHankelOperator_id_iff`) depends on `lemma5` of M1.
* Helpers: `memLp_normKernel`, `sqrt_norm_bergmanKernel_self_pos`; `eq_zero_of_forall_inner_kernelVec` (a function of `F²`
  orthogonal to all `k_w` vanishes), used for the density and for the closed graph argument of `exists_not_memLp_conj_mul`.
* Private helpers: `mem_orthogonal_fockSpace_iff` and `isCanonicalSolution_coeFn_iff` (for `u ∈ L²(ν)`, canonical means
  weak solution and `u ⟂ F²`); `IsHankelValue.eq` (uniqueness of `ḡf = u + h`); `isWeakDbarSol_conj_mul` (`∂̄(ḡh) = conj(g') h`).
* `isHankelValue_normKernel`: the claim `v ⟂ F²` is `⟨ḡk_w, k_λ⟩ = g(w) ⟨k_w, k_λ⟩`, from `inner_kernelVec` applied to `g k_λ` and `k_λ`.
* (⇒) of `isHankelOperator_iff_isCanonicalSolution` (SIMPLIFICATION): instead of passing to the limit in `L¹` on compact sets, both sides
  of the weak equation for a fixed test function `α` are inner products (`exists_inner_eq_integral_mul`), hence continuous linear
  functionals of `f` which agree on the kernels; `ContinuousLinearMap.ext_on` concludes. No closed subspace of good `f` is needed.
* (⇐) and `IsHankelOperator.isHankelValue` are corollaries of `isCanonicalSolution_iff_isHankelValue`.
* `isSymbol_polynomial`: the bound used is `|P z|² ≤ A (1 + |z - w|^{2n})`, `n = deg P`, so `lemma5` (for `σ`) is applied only with
  `k = 0` and `k = 2n`, and `exp(-2d^ε) ≤ exp(-d^ε)`.
* `exists_not_memLp_conj_mul`: the closedness of `f ↦ z f` follows from `⟨k_w, z f⟩ = w ⟨k_w, f⟩` and the density of the kernels,
  without evaluating representatives.
