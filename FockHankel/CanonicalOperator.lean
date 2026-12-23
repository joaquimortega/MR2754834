/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHankel.SchattenHankel
public import FockHankel.Russo

/-!
# The canonical solution operator in Schatten classes (Section 4)

The canonical solution operator `N` of `∂̄` on `L²(e^{-2φ})` is never Hilbert–Schmidt, and for `p >
2` it belongs to `S^p` if and only if `∫ ρ^{p-2} dm < ∞`; the same holds for its restriction to
`F²_φ`. -/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

@[expose] public noncomputable section

namespace FockHankel

variable {φ : ℂ → ℝ} {μ : Measure ℂ}

/-- **The first statement of Section 4**: the restriction to `F²_φ` of the canonical solution
operator is in `S^p`, `p > 2`, if and only if `∫ ρ^{p-2} dm < ∞`. -/
theorem canonical_fockSpace_memSchatten_iff (hφ : IsDoublingWeight φ μ) {p : ℝ} (hp : 2 < p) :
    (∃ T : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ), (∀ f : fockSpace φ,
        IsCanonicalSolution φ (f : Lp ℂ 2 (fockMeasure φ)) (T f)) ∧ MemSchatten p T) ↔
      ∫⁻ z, ENNReal.ofReal (massRadius μ z ^ (p - 2)) < ∞ := by
  sorry

/-- The restriction to `F²_φ` of the canonical solution operator is never Hilbert–Schmidt, nor in
`S^p` for any `p ≤ 2`. -/
theorem canonical_fockSpace_not_memSchatten (hφ : IsDoublingWeight φ μ) {p : ℝ} (hp : 0 < p)
    (hp2 : p ≤ 2) (T : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ))
    (hT : ∀ f : fockSpace φ, IsCanonicalSolution φ (f : Lp ℂ 2 (fockMeasure φ)) (T f)) :
    ¬ MemSchatten p T := by
  sorry

/-- The estimates of the proof of Theorem 8, first the rows and then the columns: a kernel that
satisfies the estimates of Theorem 6 has `∫ |C(z, ζ)|^q dm(ζ) ≤ A ρ(z)^{2-q}` and
`∫ |C(z, ζ)|^q dm(z) ≤ A ρ(ζ)^{2-q}` for `0 < q < 2`. -/
theorem lintegral_kernel_rpow_le (Cd : ℝ≥0) {C ε q : ℝ} (hC : 0 < C) (hε : 0 < ε) (hq : 0 < q)
    (hq2 : q < 2) :
    ∃ A : ℝ, 0 < A ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ G : ℂ → ℂ → ℂ,
      HasKernelBound μ C ε G →
        (∀ z, ∫⁻ ζ, ‖G z ζ‖ₑ ^ q ≤ ENNReal.ofReal (A * massRadius μ z ^ (2 - q))) ∧
          ∀ ζ, ∫⁻ z, ‖G z ζ‖ₑ ^ q ≤ ENNReal.ofReal (A * massRadius μ ζ ^ (2 - q)) := by
  sorry

/-- **Theorem 8**, first part: the canonical solution operator is never Hilbert–Schmidt, nor in
`S^p` for any `p ≤ 2`. -/
theorem theorem8_not_memSchatten (hφ : IsDoublingWeight φ μ) {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2)
    (T : Lp ℂ 2 (fockMeasure φ) →L[ℂ] Lp ℂ 2 (fockMeasure φ))
    (hT : ∀ f : Lp ℂ 2 (fockMeasure φ), IsCanonicalSolution φ f (T f)) : ¬ MemSchatten p T := by
  sorry

/-- **Theorem 8**: for `p > 2` the canonical solution operator is a bounded operator of
`L²(e^{-2φ})` that belongs to `S^p` if and only if `∫ ρ^{p-2} dm < ∞`. -/
theorem theorem8 (hφ : IsDoublingWeight φ μ) {p : ℝ} (hp : 2 < p) :
    (∃ T : Lp ℂ 2 (fockMeasure φ) →L[ℂ] Lp ℂ 2 (fockMeasure φ),
        (∀ f : Lp ℂ 2 (fockMeasure φ), IsCanonicalSolution φ f (T f)) ∧ MemSchatten p T) ↔
      ∫⁻ z, ENNReal.ofReal (massRadius μ z ^ (p - 2)) < ∞ := by
  sorry

end FockHankel
