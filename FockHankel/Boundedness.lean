/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHankel.Hankel
public import AnalysisToolkit.Dbar.Hormander

/-!
# Boundedness of the Hankel operators (Theorems 2 and 3)

Hörmander's theorem with the constant that corresponds to the standard Laplacian, the estimate (6),
the characterization of the bounded Hankel operators, and the remark after Theorem 3.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

@[expose] public noncomputable section

namespace FockHankel

variable {φ : ℂ → ℝ} {μ : Measure ℂ} {g : ℂ → ℂ}

/-- **Theorem 2** (Hörmander). Let `φ` be of class `C²` on the open set `Ω` with `Δφ ≥ 0`. If the
integral on the right is finite, then `∂̄u = f` has a solution with
`∫ |u|² e^{-2φ} ≤ 2 ∫ |f|² e^{-2φ}/Δφ`. The quotient `|f|²/Δφ` is taken in `[0, ∞]`: it is `0`
where `f = 0`, and `∞` where `Δφ = 0` and `f ≠ 0`. With the standard Laplacian the constant is `2`,
not `1` as in the paper. The paper also asserts the existence of a solution when the integral is
infinite; this is not used and not stated here. -/
theorem theorem2 {Ω : Set ℂ} (hΩ : IsOpen Ω) (hφ : ContDiffOn ℝ 2 φ Ω)
    (hΔ : ∀ z ∈ Ω, 0 ≤ Laplacian.laplacian φ z) {f : ℂ → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict Ω))
    (hI : ∫⁻ z in Ω, ‖f z‖ₑ ^ 2 / ENNReal.ofReal (Laplacian.laplacian φ z) *
      ENNReal.ofReal (Real.exp (-2 * φ z)) < ∞) :
    ∃ u : ℂ → ℂ, IsWeakDbarSol Ω u f ∧
      ∫⁻ z in Ω, ‖u z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-2 * φ z)) ≤
        2 * ∫⁻ z in Ω, ‖f z‖ₑ ^ 2 / ENNReal.ofReal (Laplacian.laplacian φ z) *
          ENNReal.ofReal (Real.exp (-2 * φ z)) := by
  sorry

/-- The estimate behind **(6)**: if `f ρ e^{-φ} ∈ L²` then `∂̄u = f` has a canonical solution, and
`‖u e^{-φ}‖₂ ≤ C ‖f ρ e^{-φ}‖₂`. -/
theorem exists_isCanonicalSolution (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ f : ℂ → ℂ, MemLp (fun z ↦ (massRadius μ z : ℂ) * f z) 2 (fockMeasure φ) →
        ∃ u : ℂ → ℂ, IsCanonicalSolution φ f u ∧ eLpNorm u 2 (fockMeasure φ) ≤
          ENNReal.ofReal C * eLpNorm (fun z ↦ (massRadius μ z : ℂ) * f z) 2 (fockMeasure φ) := by
  sorry

/-- The estimate **(6)** for a bounded Hankel operator: `‖H f‖ ≤ C ‖g' ρ f‖`. -/
theorem norm_hankel_apply_le (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ g : ℂ → ℂ, Differentiable ℂ g → ∀ T : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ),
        IsHankelOperator φ g T → ∀ f : fockSpace φ,
          eLpNorm (T f) 2 (fockMeasure φ) ≤ ENNReal.ofReal C *
            eLpNorm (fun z ↦ deriv g z * (massRadius μ z : ℂ) * (f : Lp ℂ 2 (fockMeasure φ)) z) 2
              (fockMeasure φ) := by
  sorry

/-- The lower estimate of the proof of Theorem 3: for a small `α`, the part of the integral of
`|H k_λ|² e^{-2φ}` over `D(λ, α ρ(λ))` is at least `c (|g'(λ)| ρ(λ))²`. -/
theorem le_setLIntegral_hankel_kernel (Cd : ℝ≥0) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ → ∃ c : ℝ, 0 < c ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ),
      IsDoublingWeight φ μ → IsDoublingWith μ Cd → ∀ K, IsBergmanKernel φ K → ∀ g : ℂ → ℂ,
        Differentiable ℂ g → ∀ w : ℂ,
          ENNReal.ofReal (c * (‖deriv g w‖ * massRadius μ w) ^ 2) ≤
            ∫⁻ z in ball w (α * massRadius μ w),
              ‖(conj (g z) - conj (g w)) * normKernel K w z‖ₑ ^ 2 ∂fockMeasure φ := by
  sorry

/-- **Theorem 3**: the Hankel operator with symbol `ḡ` extends to a bounded operator on `F²_φ` if
and only if `|g'| ρ` is bounded. -/
theorem theorem3 (hφ : IsDoublingWeight φ μ) (hg : Differentiable ℂ g) :
    (∃ T : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ), IsHankelOperator φ g T) ↔
      ∃ B : ℝ, ∀ z, ‖deriv g z‖ * massRadius μ z ≤ B := by
  sorry

/-- The norm of the Hankel operator is comparable to `sup |g'| ρ`, with constants that depend only
on the doubling constant. -/
theorem theorem3_norm (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ g : ℂ → ℂ, Differentiable ℂ g → ∀ T : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ),
        IsHankelOperator φ g T →
          (∀ z, ‖deriv g z‖ * massRadius μ z ≤ C * ‖T‖) ∧
            ∀ B : ℝ, (∀ z, ‖deriv g z‖ * massRadius μ z ≤ B) → ‖T‖ ≤ C * B := by
  sorry

/-- **The remark after Theorem 3**, corrected: if `ρ(z) ≥ c |z|^{-γ}` for `|z| > 1` and the Hankel
operator is bounded, then `g` is a polynomial of degree at most `γ + 1`. -/
theorem exists_polynomial_of_bounded (hg : Differentiable ℂ g) {B c γ : ℝ} (hc : 0 < c)
    (hγ : 0 ≤ γ) (hρ : ∀ z : ℂ, 1 < ‖z‖ → c / ‖z‖ ^ γ ≤ massRadius μ z)
    (hB : ∀ z, ‖deriv g z‖ * massRadius μ z ≤ B) :
    ∃ P : Polynomial ℂ, (∀ z, g z = P.eval z) ∧ (P.natDegree : ℝ) ≤ γ + 1 := by
  sorry

/-- The symbol of a bounded Hankel operator is a polynomial. -/
theorem IsHankelOperator.exists_polynomial (hφ : IsDoublingWeight φ μ) (hg : Differentiable ℂ g)
    {T : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ)} (hT : IsHankelOperator φ g T) :
    ∃ P : Polynomial ℂ, ∀ z, g z = P.eval z := by
  sorry

/-- **The remark after Theorem 3**, corrected: if the Hankel operator is bounded and `g` is not
constant, then `ρ` is bounded. -/
theorem massRadius_bounded_of_bounded_hankel (hφ : IsDoublingWeight φ μ) (hg : Differentiable ℂ g)
    (hne : ¬ ∃ a, ∀ z, g z = a) {B : ℝ} (hB : ∀ z, ‖deriv g z‖ * massRadius μ z ≤ B) :
    ∃ B' : ℝ, ∀ z, massRadius μ z ≤ B' := by
  sorry

end FockHankel
