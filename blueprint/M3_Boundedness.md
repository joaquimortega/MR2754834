# M3. Theorems 2 and 3
**theorem2.** ψ = 2φ, `ddbar ψ` = ¼Δψ = ½Δφ =: Λ ≥ 0. The toolkit (`AnalysisToolkit.Dbar.Hormander`, `Dbar.Duality`) has Λ > 0. Adapt the duality proof: finiteness of ∫|f|²/Λ e^{-ψ} gives f = 0 a.e. where Λ = 0, and f ∈ L²_loc (Λ is bounded on compacts), so
|∫ f γ| ≤ (∫ |f|²/Λ e^{-ψ})^{1/2} (∫ Λ|γ|² e^{ψ})^{1/2} ≤ (…)^{1/2} (∫ |∂̄γ|² e^{ψ})^{1/2} by `integral_ddbar_mul_norm_sq_mul_exp_le`, for every test function γ in Ω. The functional ∂̄γ ↦ -∫ f γ is well defined and bounded on a subspace of L²(Ω, e^{ψ});
the Riesz representation gives u. The factor: ∫|f|²/Λ = 2∫|f|²/Δφ. The solution may be taken 0 outside Ω. (The constant 1 of the paper is false: φ = |z|², f = 1, u = z̄. NOTEBOOK.)

**exists_isCanonicalSolution (6).** Φ from `proposition2_9`: |φ-Φ| ≤ A, ΔΦ ≥ A⁻¹/ρ². Theorem 2 with Φ on ℂ: a solution with ∫|u|²e^{-2Φ} ≤ 2A ∫|f|²ρ²e^{-2Φ}; replacing Φ by φ costs e^{4A}. Subtract the Bergman projection (`isCanonicalSolution_sub_bergmanProj`), the norm does not increase.
**norm_hankel_apply_le.** If the right side is ∞ nothing to prove. Otherwise apply the previous result to conj(g') f; T f is the canonical solution (M2, with `IsHankelOperator.isSymbol`), and it is unique (`IsCanonicalSolution.ae_eq`).

**le_setLIntegral_hankel_kernel.** `le_norm_normKernel`: |k_w(z)|e^{-φ(z)} ≥ c/ρ(w) on |z-w| < r₀ρ(w). Let α ≤ α₀ = min(r₀,1/4), r = αρ(w), h = g - g(w). Then ∫_{D(w,r)} |h|²|k_w|²dν ≥ (c/ρ(w)²)∫_{D(w,r)}|h|²dm. By Cauchy's estimate
|g'(w)| ≤ (2/r) max_{|z-w|=r/2}|h| and by subharmonicity |h(z)|² ≤ (4/(πr²)) ∫_{D(z,r/2)}|h|² ≤ (4/(πr²))∫_{D(w,r)}|h|². So |g'(w)|²r⁴ ≤ C∫_{D(w,r)}|h|². (The last step is `AnalysisToolkit.ofReal_norm_deriv_sq_le_setLIntegral_ball` applied to g - g(w), R = αρ(w).)
**theorem3.** (⇒) ‖T k_w‖ ≤ ‖T‖ and (5). (⇐) g is a polynomial (`exists_polynomial_of_bounded` with (2)), so a symbol. For f ∈ F², ρ g' f ∈ L²(ν), so there is a canonical solution T f of ∂̄u = conj(g') f with ‖T f‖ ≤ C B ‖f‖; by uniqueness T is linear. M2 (⇐) says that T is the Hankel operator.
**theorem3_norm.** The same estimates: for the second part `norm_hankel_apply_le`.
**exists_polynomial_of_bounded.** |g'(z)| ≤ (B/c)|z|^γ for |z| > 1: Cauchy's estimates for the coefficients of g' (search Mathlib/Tau Ceti `Liouville`): g' is a polynomial of degree ≤ γ.
**massRadius_bounded_of_bounded_hankel.** With (2), g is a nonconstant polynomial, |g'| ≥ c > 0 outside a compact set, where ρ ≤ B/c; on the compact set ρ is continuous.
**IsHankelOperator.exists_polynomial**: Theorem 3 (⇒), (2) and `exists_polynomial_of_bounded`.
**theorem2, how.** The public `exists_isWeakDbarSol_of_forall_setLIntegral_le` needs K > 0. Copy the private lemma `exists_solution_of_norm_le` of `AnalysisToolkit/Dbar/Duality.lean` with its helpers `mulTest`, `mulDbarTest` (needs only continuity of a, b); use a = e^{ψ/2}, b = √Λ e^{ψ/2},
F = f/b where b ≠ 0 and 0 elsewhere. Then bF = f a.e., because f = 0 a.e. on {Λ = 0}, and the solution is a·u.
**exists_polynomial_of_bounded, how.** `Differentiable.exists_eq_polynomial_eval_of_isBigO_pow` takes a natural exponent: apply it to g with ⌈γ⌉₊+1 to get a polynomial; then `Polynomial.isEquivalent_cobounded_leading_monomial` and |P'(z)| ≤ C|z|^γ give deg P' ≤ γ (second step proved in `scratch/rv1`).
