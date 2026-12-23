/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHankel.Defs
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Modulus
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.HilbertSchmidt

/-!
# Schatten classes of operators between Hilbert spaces

The facts on `S^p` that Sections 2 and 3 of the paper use: the definition with the eigenvalues of
`(T* T)^{1/2}` (`memSchatten_iff_eigenvalues`), the criterion of Gohberg and Krein with orthonormal
bases for `p ≥ 2` (`memSchatten_iff_forall_hilbertBasis`), the ideal property, and the relation
between `T ∈ S^p` and `T* T ∈ S^{p/2}`. For `p ≥ 1` this is the class
`TauCeti.OperatorIdealFamily.schatten` of Tau Ceti; here exponents `p < 1` are needed too.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

@[expose] public noncomputable section

namespace FockHankel

universe u

variable {E : Type u} {F G H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `b` is an orthonormal basis of eigenvectors of `(T* T)^{1/2}`, with eigenvalues `s i ≥ 0`. -/
structure IsSingularBasis (T : E →L[ℂ] F) {ι : Type*} (b : HilbertBasis ι ℂ E) (s : ι → ℝ) :
    Prop where
  nonneg : ∀ i, 0 ≤ s i
  apply_eq : ∀ i, (T.adjoint ∘L T) (b i) = ((s i ^ 2 : ℝ) : ℂ) • b i

/-- A compact operator has a basis of singular vectors. -/
theorem exists_isSingularBasis {T : E →L[ℂ] F} (hT : IsCompactOperator T) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ E) (s : ι → ℝ), IsSingularBasis T b s := by
  sorry

/-- The sum of the `p`-th powers of the singular numbers, computed in a basis of singular vectors.
-/
theorem tsum_singularValue_rpow_eq {T : E →L[ℂ] F} {ι : Type*} {b : HilbertBasis ι ℂ E} {s : ι → ℝ}
    (h : IsSingularBasis T b s) {p : ℝ} (hp : 0 < p) :
    ∑' n, (T.singularValue n : ℝ≥0∞) ^ p = ∑' i, ENNReal.ofReal (s i) ^ p := by
  sorry

omit [CompleteSpace E] [CompleteSpace F] in
/-- `T ∈ S^p` in terms of a sum in `[0, ∞]`. -/
theorem memSchatten_iff_tsum_lt_top {p : ℝ} (hp : 0 < p) {T : E →L[ℂ] F} :
    MemSchatten p T ↔ ∑' n, (T.singularValue n : ℝ≥0∞) ^ p < ∞ := by
  sorry

omit [CompleteSpace E] in
/-- The operators of `S^p` are compact. -/
theorem MemSchatten.isCompactOperator {p : ℝ} (hp : 0 < p) {T : E →L[ℂ] F} (hT : MemSchatten p T) :
    IsCompactOperator T := by
  sorry

/-- **The definition of the paper** (end of Section 2): `T ∈ S^p` if and only if `T` is compact and
the eigenvalues of `(T* T)^{1/2}`, repeated according to their multiplicity, are in `ℓ^p`. -/
theorem memSchatten_iff_eigenvalues {p : ℝ} (hp : 0 < p) (T : E →L[ℂ] F) :
    MemSchatten p T ↔ IsCompactOperator T ∧ ∃ (ι : Type u) (b : HilbertBasis ι ℂ E) (s : ι → ℝ),
      (∀ i, 0 ≤ s i) ∧ (∀ i, (T.adjoint ∘L T) (b i) = ((s i ^ 2 : ℝ) : ℂ) • b i) ∧
        Summable fun i ↦ s i ^ p := by
  sorry

omit [CompleteSpace E] [CompleteSpace F] in
/-- The classes `S^p` increase with `p`. -/
theorem MemSchatten.mono {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {T : E →L[ℂ] F}
    (hT : MemSchatten p T) : MemSchatten q T := by
  sorry

/-- **Jensen's inequality** for the singular numbers: `‖T x‖^p ≤ ∑ s_i^p |⟨x, b_i⟩|²` for `p ≥ 2`
and `‖x‖ ≤ 1`. -/
theorem ofReal_norm_apply_rpow_le {T : E →L[ℂ] F} {ι : Type*} {b : HilbertBasis ι ℂ E} {s : ι → ℝ}
    (h : IsSingularBasis T b s) {p : ℝ} (hp : 2 ≤ p) {x : E} (hx : ‖x‖ ≤ 1) :
    ENNReal.ofReal (‖T x‖ ^ p) ≤ ∑' i, ENNReal.ofReal (s i) ^ p * ‖⟪b i, x⟫_ℂ‖ₑ ^ 2 := by
  sorry

/-- For `p ≥ 2` and every orthonormal basis, `∑ ‖T b_i‖^p` is at most the sum of the `p`-th powers
of the singular numbers. -/
theorem tsum_norm_apply_rpow_le {p : ℝ} (hp : 2 ≤ p) (T : E →L[ℂ] F) {ι : Type*}
    (b : HilbertBasis ι ℂ E) :
    ∑' i, ENNReal.ofReal (‖T (b i)‖ ^ p) ≤ ∑' n, (T.singularValue n : ℝ≥0∞) ^ p := by
  sorry

/-- **The criterion of Gohberg and Krein** used in the proof of Theorem 5: for `p ≥ 2` a bounded
operator `T` is in `S^p` if and only if `∑ ‖T b_i‖^p < ∞` for every orthonormal basis `(b_i)`. -/
theorem memSchatten_iff_forall_hilbertBasis {p : ℝ} (hp : 2 ≤ p) (T : E →L[ℂ] F) :
    MemSchatten p T ↔
      ∀ (ι : Type u) (b : HilbertBasis ι ℂ E), Summable fun i ↦ ‖T (b i)‖ ^ p := by
  sorry

omit [CompleteSpace E] in
/-- If `‖T x‖ ≤ C ‖S x‖` for all `x` and `S ∈ S^p`, `p > 0`, then `T ∈ S^p`. -/
theorem MemSchatten.of_norm_apply_le {p : ℝ} (hp : 0 < p) {S : E →L[ℂ] G} (hS : MemSchatten p S)
    {T : E →L[ℂ] F} {C : ℝ} (h : ∀ x, ‖T x‖ ≤ C * ‖S x‖) : MemSchatten p T := by
  sorry

omit [CompleteSpace E] [CompleteSpace F] [CompleteSpace G] [CompleteSpace H] in
/-- The ideal property of `S^p`. -/
theorem MemSchatten.comp_comp {p : ℝ} (hp : 0 < p) {T : F →L[ℂ] G} (hT : MemSchatten p T)
    (A : G →L[ℂ] H) (B : E →L[ℂ] F) : MemSchatten p (A ∘L T ∘L B) := by
  sorry

/-- `T* T ∈ S^{p/2}` if and only if `T ∈ S^p`. -/
theorem memSchatten_adjoint_comp_self_iff {p : ℝ} (hp : 0 < p) (T : E →L[ℂ] F) :
    MemSchatten (p / 2) (T.adjoint ∘L T) ↔ MemSchatten p T := by
  sorry

end FockHankel
