/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHankel.Compactness
public import FockHankel.Schatten

/-!
# Hankel operators in Schatten classes (Theorem 5)

The inequality (8) for the values of an operator on the normalized kernels, and the
characterization of the Hankel operators in `S^p`, `p > 2`; for `p ≤ 2` only the constant symbols
give operators in `S^p`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

@[expose] public noncomputable section

namespace FockHankel

variable {φ : ℂ → ℝ} {μ : Measure ℂ} {g : ℂ → ℂ}

/-- **The inequality (8)**: `∫ ‖T k_λ‖^p ρ(λ)⁻² dm(λ) ≤ C ‖T‖_{S^p}^p` for `p ≥ 2` and every bounded
operator `T` from `F²_φ` to a Hilbert space. The constant depends only on the doubling constant. -/
theorem lintegral_norm_normKernel_rpow_le (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ K, IsBergmanKernel φ K → ∀ k : ℂ → fockSpace φ,
        (∀ w, (k w : Lp ℂ 2 (fockMeasure φ)) =ᵐ[fockMeasure φ] normKernel K w) →
        ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
          (T : fockSpace φ →L[ℂ] H) (p : ℝ), 2 ≤ p →
            ∫⁻ w, ENNReal.ofReal (‖T (k w)‖ ^ p / massRadius μ w ^ 2) ≤
              ENNReal.ofReal C * ∑' n, (T.singularValue n : ℝ≥0∞) ^ p := by
  sorry

/-- The subharmonicity argument in the proof of Theorem 5: if `g' ρ ∈ L^p(ρ⁻² dm)`, then
`|g'| ρ → 0` at infinity. -/
theorem tendsto_of_lintegral_lt_top (hφ : IsDoublingWeight φ μ) (hg : Differentiable ℂ g) {p : ℝ}
    (hp : 0 < p) (hI : ∫⁻ z, ENNReal.ofReal
      ((‖deriv g z‖ * massRadius μ z) ^ p / massRadius μ z ^ 2) < ∞) :
    Tendsto (fun z ↦ ‖deriv g z‖ * massRadius μ z) (cocompact ℂ) (𝓝 0) := by
  sorry

/-- The Toeplitz operator of the proof of Theorem 5: `⟨M* M f, h⟩ = ∫ f h̄ |m|² e^{-2φ} dm` for the
multiplication `M f = m f`. -/
theorem inner_adjoint_comp_self_eq (hφ : IsDoublingWeight φ μ) {m : ℂ → ℂ}
    {M : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ)} (hM : IsMulOperator φ m M) (f h : fockSpace φ) :
    haveI := completeSpace_fockSpace hφ
    ⟪h, (M.adjoint ∘L M) f⟫_ℂ =
      ∫ z, (f : Lp ℂ 2 (fockMeasure φ)) z * conj ((h : Lp ℂ 2 (fockMeasure φ)) z) *
        ((‖m z‖ ^ 2 : ℝ) : ℂ) ∂fockMeasure φ := by
  sorry

/-- The sufficiency part for the multiplication operator: if `∫ |m|^p ρ⁻² dm < ∞`, `p ≥ 2`, and the
operator `M f = m f` is compact, then `M ∈ S^p`. As in the paper, the proof shows that the Toeplitz
operator `M* M` is in `S^{p/2}`. -/
theorem memSchatten_mulOperator (hφ : IsDoublingWeight φ μ) {m : ℂ → ℂ} (hm : Measurable m)
    {M : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ)} (hM : IsMulOperator φ m M)
    (hc : IsCompactOperator M) {p : ℝ} (hp : 2 ≤ p)
    (hI : ∫⁻ z, ENNReal.ofReal (‖m z‖ ^ p / massRadius μ z ^ 2) < ∞) : MemSchatten p M := by
  sorry

/-- The necessity part of **Theorem 5**, for `p ≥ 2`. -/
theorem lintegral_lt_top_of_memSchatten (hφ : IsDoublingWeight φ μ) (hg : Differentiable ℂ g)
    {T : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ)} (hT : IsHankelOperator φ g T) {p : ℝ}
    (hp : 2 ≤ p) (hS : MemSchatten p T) :
    ∫⁻ z, ENNReal.ofReal ((‖deriv g z‖ * massRadius μ z) ^ p / massRadius μ z ^ 2) < ∞ := by
  sorry

/-- **Theorem 5**: for `p > 2` the Hankel operator with symbol `ḡ` is in `S^p` if and only if
`g' ρ ∈ L^p(ρ⁻² dm)`. -/
theorem theorem5 (hφ : IsDoublingWeight φ μ) (hg : Differentiable ℂ g) {p : ℝ} (hp : 2 < p) :
    (∃ T : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ), IsHankelOperator φ g T ∧ MemSchatten p T) ↔
      ∫⁻ z, ENNReal.ofReal ((‖deriv g z‖ * massRadius μ z) ^ p / massRadius μ z ^ 2) < ∞ := by
  sorry

/-- **Theorem 5**, second part: a Hankel operator that is Hilbert–Schmidt, or in `S^p` with
`0 < p ≤ 2`, has a constant symbol. -/
theorem theorem5_hilbertSchmidt (hφ : IsDoublingWeight φ μ) (hg : Differentiable ℂ g)
    {T : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ)} (hT : IsHankelOperator φ g T) {p : ℝ}
    (hp : 0 < p) (hp2 : p ≤ 2) (hS : MemSchatten p T) : ∃ a, ∀ z, g z = a := by
  sorry

end FockHankel
