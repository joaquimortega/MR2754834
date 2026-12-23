# M5. Schatten classes
Tools: `TauCeti/Analysis/OperatorIdeal/ApproximationNumber/{Basic,Schmidt,Compact,Modulus,Adjoint,HilbertSchmidt}.lean`, `TauCeti/Topology/Order/DecreasingRearrangement.lean`, Mathlib `HilbertBasis`, `Orthonormal.exists_hilbertBasis_extension`.
**exists_isSingularBasis.** `IsCompactOperator.exists_orthonormal_hasSum_rankOne`: T x = Σσ_i⟨v_i,x⟩u_i, σ_i > 0. Extend (v_i) to a Hilbert basis indexed by a subset of E (hence `Type u`), with s = 0 on the new vectors, where T vanishes.
**tsum_singularValue_rpow_eq.** (i) If s_i → 0 along the cofinite filter: T is compact, σ_n(T) = decreasing rearrangement of s, #{n : σ_n > t} = #{i : s_i > t} for t > 0 (`setOf_lt_decreasingRearrangement`), and the layer-cake formula for the two counting measures.
(ii) If not, infinitely many s_i ≥ ε, so the right side is ∞; T is not compact (T b_i has norm s_i, orthogonal images), so σ_n does not tend to 0 (`isCompactOperator_iff_tendsto_singularValue`) and the left side is ∞.
**memSchatten_iff_tsum_lt_top, isCompactOperator** (`isCompactOperator_of_summable_singularValue_rpow`), **memSchatten_iff_eigenvalues, mono** (σ_n → 0, so σ_n ≤ 1 eventually): direct.
**ofReal_norm_apply_rpow_le.** ‖T x‖² = ⟨x,T*T x⟩ = Σ s_i²|⟨b_i,x⟩|², weights w_i = |⟨b_i,x⟩|² with Σw_i ≤ 1 (Bessel/Parseval); (Σw_i s_i²)^{p/2} ≤ Σ w_i s_i^p by Hölder/Jensen since p/2 ≥ 1. If s is unbounded? It is not: s_i = ‖T b_i‖ ≤ ‖T‖.
**tsum_norm_apply_rpow_le.** If the right side is ∞ trivial. Otherwise T is compact; take a basis (e_i) of singular vectors, apply the previous estimate to x = b_j and sum in j: Σ_j|⟨e_i,b_j⟩|² = 1.
**memSchatten_iff_forall_hilbertBasis.** (⇒) previous. (⇐) First T is compact: otherwise there is ε > 0 such that for every finite-dimensional V there is a unit x ⟂ V with ‖T x‖ ≥ ε (if not, ‖T - T P_V‖ ≤ ε for some V, for every ε, and T is a limit of finite-rank operators).
Choose inductively an orthonormal sequence with ‖T x_n‖ ≥ ε, extend it to a Hilbert basis: the sum diverges. Then apply the hypothesis to a basis of singular vectors: ‖T b_i‖ = s_i.
**MemSchatten.of_norm_apply_le.** `singularValue_le_mul_of_forall_norm_apply_le`, or the criterion, as in the paper: ‖T b_i‖^p ≤ C^p‖S b_i‖^p for every basis. Use the criterion (C may be negative: then T = 0 or replace C by |C|).
**comp_comp**: `singularValue_comp_comp_le`. **memSchatten_adjoint_comp_self_iff**: both sides imply compactness of T (‖T x‖² ≤ ‖T*T x‖‖x‖); a singular basis of T with s is a singular basis of T*T with s²; use `tsum_singularValue_rpow_eq` twice.

**Implementation.** Referee 2 proved everything in Lean: `/data/lean/papers-lean/MR2754834/scratch/rv2/s1.lean` (read only), with remarks in `reviews/rv2_schatten.md` (findings 3–6, 13). There, `exists_isSingularBasis` goes through the eigenvectors of T*T, `tsum_singularValue_rpow_eq`
needs no case distinction, and `of_norm_apply_le` uses `singularValue_le_mul_of_forall_norm_apply_le` instead of the criterion. Port it.

## Implementation notes
All statements of `Schatten.lean` are proved (port of referee 2's proofs). Where the proofs differ from the text above:
* `exists_isSingularBasis` uses the eigenvectors of the compact operator T*T (private `exists_isSingularBasis_of_adjoint_comp_self`, which needs only T*T compact), not the Schmidt series.
* `tsum_singularValue_rpow_eq` needs no case distinction: the two counting functions agree (private `count_lt_singularValue_eq`), then the layer-cake formula. SIMPLIFICATION.
* (⇐) of the criterion: a non-compact T has σ_n > ε for all n (`isCompactOperator_iff_tendsto_singularValue`), which gives the orthonormal sequence (`singularValue_le_nnnorm_comp_orthogonal`).
* `MemSchatten.of_norm_apply_le` compares singular numbers (`singularValue_le_mul_of_forall_norm_apply_le`), not through the criterion.
* `memSchatten_adjoint_comp_self_iff`: both sides give compactness of T*T only; compactness of T is not needed. SIMPLIFICATION.
* Public additions: `IsSingularBasis.eq_norm`, `IsSingularBasis.pairwise`, `tsum_ofReal_rpow_eq_lintegral_count` (layer cake for a sum of p-th powers, also used in M6), `coe_rpow_eq_ofReal`, `IsSingularBasis.adjoint_comp_self`.
* The lemmas on counting functions and on non-compact operators are stated over any `RCLike` field.
