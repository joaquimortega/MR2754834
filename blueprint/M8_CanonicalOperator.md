# M8. Theorem 8
**canonical_fockSpace_***: g(z) = z, `isHankelOperator_id_iff`, Theorem 5: (1·ρ)^p/ρ² = ρ^{p-2}.
**lintegral_kernel_rpow_le.** A complete Lean proof by the referee is in `scratch/rv3/` of the main folder (`/data/lean/papers-lean/MR2754834/scratch/rv3/`, read only); also `theorem8` modulo the unitary operator.
Near part: ζ = z is a null set; `dist z ζ ≤ ρ(z)` is closed, so use `lemma2` with r = 2, and |z-ζ| < 2ρ(z) ≤ 2cρ(ζ); the integral of |w|^{-q} on a disc is `MMO.ExMeasure.lintegral_ball_zero_norm_rpow` with γ = -q after a translation.
Far part, for s ∈ {2, 2-q}: ∫ρ(ζ)^{s-2}exp(-q d(z,ζ)^ε)dm(ζ) = ∫ρ(ζ)^s exp(-q d^ε)dσ(ζ) ≤ Cρ(z)^s∫exp(-(q/2)d^ε)dσ(ζ) ≤ Aρ(z)^s, by `massRadius_rpow_mul_exp_le` with c = q and exponent s, then `WeightedFock.lemma2_7` with c = q/2, k = 0, and `phiDist_comm`.
Rows: s = 2, times ρ(z)^{-q}. Columns: s = 2-q with z and ζ exchanged.
**theorem8_not_memSchatten.** The restriction T∘(inclusion of F²) is in S^p (`comp_comp`), and it is the operator of the previous part.
**theorem8.** (⇒) restriction to F². (⇐) q = p' ∈ (1,2). ∫ρ^{p-2} < ∞ and ρ 1-Lipschitz give that ρ is bounded: ρ ≥ ρ(z)/2 on D(z,ρ(z)/2), so cρ(z)^p ≤ ∫ρ^{p-2}. So the canonical operator N is bounded (`bounded_canonicalOperator_iff` of `WeightedFock`), and by `theorem1_2` it has the kernel e^{φ(z)-φ(ζ)}C(z,ζ) with `HasKernelBound`.
mixedNormPow of C: ∫(Aρ(z)^{2-q})^{p/q}dm = A^{p/q}∫ρ^{p-2} because (2-q)p/q = p-2; the same for C*. Theorem 7 with μ = dm: S ∈ S^p on L²(dm). U f = f e^{φ} is a unitary operator L²(dm) → L²(ν), N = U S U⁻¹ (check a.e. on f ∈ L²(ν)), and `comp_comp`.
Names: `isAdmissible_of_memLp`, `memLp_fockMeasure_iff`, `IsCanonicalSolution.congr_ae`, unitary operator `TauCeti.weightL2Isometry` (`TauCeti.MeasureTheory.Function.WeightL2Isometry`, weight e^{-2φ}).
