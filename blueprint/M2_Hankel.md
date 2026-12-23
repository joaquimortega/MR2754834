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
