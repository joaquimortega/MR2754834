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

## Implementation notes
* All declarations of `CanonicalOperator.lean` are proved.
* `lintegral_kernel_rpow_le` follows the text above; private helpers: `setLIntegral_ball_dist_rpow` (integral of `|ζ-z|^{-q}` on a disc, from
  `TauCeti.integral_norm_sub_rpow_ball`), `lintegral_rpow_mul_exp_phiDist_le` (far part), `enorm_rpow_le_of_hasKernelBound` (pointwise bounds),
  `lintegral_le_of_le_near_add_far` (one row or column).
* "Never in `S^p`" on `F²` is `theorem5_hilbertSchmidt` applied to `N` itself, through `isHankelOperator_id_iff`.
* SIMPLIFICATION. `theorem8` (⇐) does not show that `ρ` is bounded, nor that `N` is bounded beforehand: Theorem 7 gives a bounded `S` on `L²(dm)`
  (`exists_memSchatten_of_hasKernelBound`), `T f = U⁻¹SU f` is a.e. equal to `kernelOp φ G f` (`exists_memSchatten_conj_weight`), hence in
  `L²(ν)`, and it is itself the solution that `theorem1_2` asks for.
* `U` is `TauCeti.weightL2Isometry`; `fockMeasure φ` is by definition the measure `volume.withDensity (ofReal ∘ e^{-2φ})`, so no bridge lemma is needed.
* NOTEBOOK (p. 361, estimate of `∫|C(z,ζ)|^{p'} dm(z)`): the last display has `dm(z)/ρ²(ζ)`; Lemma 5 needs `dm(z)/ρ²(z)`.
