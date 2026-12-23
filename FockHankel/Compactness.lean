/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHankel.Boundedness
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic

/-!
# Compactness of the Hankel operators (Theorem 4)

The multiplication operator `M f = g' ρ f` from `F²_φ` to `L²(e^{-2φ})`, its truncations, and the
characterization of the compact Hankel operators.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

@[expose] public noncomputable section

namespace FockHankel

variable {φ : ℂ → ℝ} {μ : Measure ℂ} {g : ℂ → ℂ}

/-- `M` is the operator of multiplication by `m`, from `F²_φ` to `L²(e^{-2φ})`. -/
def IsMulOperator (φ : ℂ → ℝ) (m : ℂ → ℂ) (M : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ)) : Prop :=
  ∀ f : fockSpace φ, M f =ᵐ[fockMeasure φ] fun z ↦ m z * (f : Lp ℂ 2 (fockMeasure φ)) z

/-- Multiplication by a bounded measurable function is a bounded operator. -/
theorem exists_isMulOperator (φ : ℂ → ℝ) {m : ℂ → ℂ} (hm : Measurable m) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ z, ‖m z‖ ≤ B) :
    ∃ M : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ), IsMulOperator φ m M ∧ ‖M‖ ≤ B := by
  sorry

/-- The truncated multiplication operator is compact, by Montel's theorem. -/
theorem isCompactOperator_of_bounded_support (hφ : IsDoublingWeight φ μ) {m : ℂ → ℂ}
    (hm : Measurable m) {B R : ℝ} (hB : ∀ z, ‖m z‖ ≤ B) (hR : ∀ z, R ≤ ‖z‖ → m z = 0)
    {M : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ)} (hM : IsMulOperator φ m M) :
    IsCompactOperator M := by
  sorry

/-- `M f = m f` is compact if `m` is continuous and tends to `0` at infinity. -/
theorem isCompactOperator_of_tendsto_zero (hφ : IsDoublingWeight φ μ) {m : ℂ → ℂ}
    (hm : Continuous m) (h0 : Tendsto m (cocompact ℂ) (𝓝 0))
    {M : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ)} (hM : IsMulOperator φ m M) :
    IsCompactOperator M := by
  sorry

/-- The estimate **(7)**, a case of the theorem of Riesz and Tamarkin: on a relatively compact
subset of `L²(ν)` the integrals of `|f|²` outside large discs are uniformly small. -/
theorem exists_setLIntegral_compl_ball_le {ν : Measure ℂ} {S : Set (Lp ℂ 2 ν)}
    (hS : TotallyBounded S) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ f ∈ S, ∫⁻ z in (ball 0 R)ᶜ, ‖f z‖ₑ ^ 2 ∂ν ≤ ε := by
  sorry

/-- **Theorem 4**: the Hankel operator with symbol `ḡ` is compact if and only if
`|g'(λ)| ρ(λ) → 0` when `|λ| → ∞`. -/
theorem theorem4 (hφ : IsDoublingWeight φ μ) (hg : Differentiable ℂ g) :
    (∃ T : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ),
        IsHankelOperator φ g T ∧ IsCompactOperator T) ↔
      Tendsto (fun z ↦ ‖deriv g z‖ * massRadius μ z) (cocompact ℂ) (𝓝 0) := by
  sorry

end FockHankel
