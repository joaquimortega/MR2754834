# M7. Theorem 5
**(8) `lintegral_norm_normKernel_rpow_le`.** If the right side is ∞ trivial. Otherwise T is compact (M5); let (e_i), (s_i) be a singular basis. By M5 (Jensen) ‖T k_w‖^p ≤ Σs_i^p|⟨e_i,k_w⟩|², and |⟨e_i,k_w⟩|² = |e_i(w)|²/K(w,w) ≤ C|e_i(w)|²e^{-2φ(w)}ρ(w)² (3).
Integrate ρ(w)⁻²dm(w) term by term: ∫|e_i|²e^{-2φ} = 1. So the integral is ≤ CΣs_i^p. This replaces the interpolation of the paper: for p = 2 it is the paper's computation, and Jensen's inequality for the probability weights |⟨e_i,k_w⟩|² gives p > 2. `lintegral_mono` first (no measurability of w ↦ ‖T(k w)‖ is needed), then `lintegral_tsum`: the index set must be countable (`fockMeasure φ` is s-finite, so `Lp.SecondCountableTopology`, `fockSpace φ` is separable, and
`Orthonormal.countable_of_separableSpace` of Tau Ceti, `Analysis/InnerProductSpace/Orthonormal/Basic`), and |e_i(w)|² is measurable (entire representative).
**tendsto_of_lintegral_lt_top.** |g'|^p is subharmonic (`AnalysisToolkit.ofReal_pi_mul_sq_mul_norm_rpow_le_setLIntegral_ball`); with r = ρ(z)/2 and `lemma2` (two-sided, so p-2 may be negative): (|g'(z)|ρ(z))^p ≤ C∫_{D(z,ρ(z)/2)}|g'|^pρ^{p-2}dm. As ρ(z) ≤ ρ(0)+|z|, the disc lies in {|ζ| ≥ (|z|-ρ(0))/2}, and the tail of a convergent integral tends to 0.
**inner_adjoint_comp_self_eq**: ⟨h, M*M f⟩ = ⟨M h, M f⟩ as an integral.
**memSchatten_mulOperator** (the Toeplitz argument of the paper). M is compact; let (e_i),(s_i) be a singular basis, so λ_i = s_i² are the eigenvalues of T_G = M*M, G = |m|². λ_i = ⟨T_G e_i,e_i⟩ = ∫|e_i|²G dν. |e_i|²dν is a probability measure, so by Jensen λ_i^{p/2} ≤ ∫G^{p/2}|e_i|²dν.
Σ_i|e_i(z)|² ≤ K(z,z) (Bessel with `kernelVec`, `inner_kernelVec`; here finite sets of indices suffice), K(z,z)e^{-2φ(z)} ≤ C/ρ(z)². Hence Σλ_i^{p/2} ≤ C∫G^{p/2}ρ⁻²dm < ∞, T_G ∈ S^{p/2}, and M ∈ S^p by `memSchatten_adjoint_comp_self_iff`.
**lintegral_lt_top_of_memSchatten.** `le_setLIntegral_hankel_kernel` (α = α₀) and (5): (|g'(w)|ρ(w))² ≤ C‖T k_w‖²; raise to p/2 and use (8).
**theorem5.** (⇒) previous. (⇐) `tendsto_of_lintegral_lt_top`, so |g'|ρ is bounded (continuous), T exists by Theorem 3, M_{g'ρ} is compact (M4) and in S^p, and ‖T f‖ ≤ C‖M f‖ (`norm_hankel_apply_le`) with `MemSchatten.of_norm_apply_le`.
**theorem5_hilbertSchmidt.** `MemSchatten.mono` to exponent 2; then ∫|g'|²dm < ∞ and |g'(z)|² ≤ (πr²)⁻¹∫|g'|² → 0 as r → ∞. So g' = 0 (same sub-mean value lemma; `is_const_of_deriv_eq_zero`).
The referee's shorter proof of `memSchatten_mulOperator` (criterion of Gohberg and Krein for M directly, no compactness needed) goes to the notebook as a simplification; formalize the Toeplitz argument.

## Implementation notes
* All seven statements are proved. Private helpers: `lintegral_enorm_sq_eq`, `lintegral_enorm_sq_representative`,
  `lintegral_weight_mul_enorm_sq` (norms as lower integrals), `kernel_diag` (`K(w,w) ≃ e^{2φ(w)}/ρ(w)²`, from
  `WeightedFock.proposition2_10`), `eq_kernelVec`, `norm_inner_kernelVec_sq`, `countable_of_orthonormal`.
* `tendsto_of_lintegral_lt_top` is split into the local estimate `exists_rpow_norm_deriv_mul_massRadius_le` and the vanishing of the tails,
  `tendsto_setLIntegral_compl_ball` (continuity from above of the finite measure `F dm` on the complements of the discs of integer radius).
  For both signs of `p-2`: `ρ(z)^{p-2} ≤ c^{|p-2|} ρ(ζ)^{p-2}`, by `MMO.ExMeasure.rpow_mem_of_mem_Icc` applied to `ρ(z)/ρ(ζ)`.
* `memSchatten_mulOperator`: the Toeplitz argument, with `M*M` self-adjoint, so the singular basis of `M` is one of `M*M` with eigenvalues `s_i²`.
  Jensen is `ofReal_norm_mulOperator_rpow_le` (monotonicity in the exponent, `2 ≤ p`, of the norms of the probability measure `|b_i|² dν`),
  stated for `‖M b_i‖^p`; `s_i = ‖M b_i‖` is `IsSingularBasis.eq_norm`. Bessel is `sum_enorm_sq_le_norm_kernel`.
* `inner_adjoint_comp_self_eq` is proved (the formula of the paper) but not used.
* `theorem5` uses only `2 ≤ p`; the strict inequality of the frozen statement is that of the paper (for `p = 2` both sides hold only for constant `g`).
* SIMPLIFICATION (`memSchatten_mulOperator`, referee rv3): Jensen and Bessel give `∑ ‖M b_i‖^p ≤ C ∫ |m|^p ρ⁻² dm` for every Hilbert basis, so
  `memSchatten_iff_forall_hilbertBasis` gives `M ∈ S^p` directly: neither compactness of `M` (hypothesis `hc`) nor `M*M` is needed.
* NOTEBOOK: p. 358, proof of Theorem 5: "in order to show that `M_{b'ρ} ∈ S^p`" should read `M_{g'ρ}`.
* NOTEBOOK: p. 358, "cannot be Hilbert–Schmidt for nonconstant symbols": the unstated step is that an entire function in `L²(dm)` vanishes.
