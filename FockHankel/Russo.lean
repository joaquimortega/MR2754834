/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHankel.Schatten
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.HilbertSchmidt
public import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Integral operators in Schatten classes (Theorem 7)

Theorem 7 of the paper, a theorem of B. Russo, *On the Hausdorff–Young theorem for integral
operators*, Pacific J. Math. **68** (1977): if `p ≥ 2` and the kernel `G` and its adjoint are in
`L^p(L^{p'})`, then the integral operator with kernel `G` is in `S^p`. The paper quotes it; the
proof here cuts the kernel at a height that depends on the point, and uses Schur's test for one
part and the Hilbert–Schmidt norm for the other. -/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

@[expose] public noncomputable section

namespace FockHankel

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Russo's theorem** for a kernel on `X × Y`, with an estimate of the singular numbers in which
the constant is explicit and depends only on `p`. (For `p = 2` the quotient is `0` in Lean, and the
constant is `1`.) -/
theorem exists_memSchatten_of_mixedNormPow {p q : ℝ} (hp : 2 ≤ p) (hpq : p.HolderConjugate q)
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν] {G : X → Y → ℂ}
    (hG : AEStronglyMeasurable (Function.uncurry G) (μ.prod ν)) (h₁ : mixedNormPow μ ν p q G < ∞)
    (h₂ : mixedNormPow ν μ p q (fun y x ↦ conj (G x y)) < ∞) :
    ∃ T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ,
      (∀ f : Lp ℂ 2 ν, (∀ᵐ x ∂μ, Integrable (fun y ↦ G x y * f y) ν) ∧
        T f =ᵐ[μ] fun x ↦ ∫ y, G x y * f y ∂ν) ∧
      ∑' n, (T.singularValue n : ℝ≥0∞) ^ p ≤ ENNReal.ofReal (max 1 (2 ^ p * p / (p - 2))) *
        (mixedNormPow μ ν p q G + mixedNormPow ν μ p q fun y x ↦ conj (G x y)) := by
  sorry

/-- **Theorem 7** (Russo). Let `p ≥ 2`, `1/p + 1/q = 1` and let `μ` be `σ`-finite. If `G` and
`G*(x, y) = conj G(y, x)` are in `L^p(L^q)`, then the integral operator with kernel `G` is a bounded
operator on `L²(μ)` and it belongs to `S^p`. -/
theorem theorem7 (μ : Measure X) [SigmaFinite μ] {p q : ℝ} (hp : 2 ≤ p) (hpq : p.HolderConjugate q)
    {G : X → X → ℂ} (hG : AEStronglyMeasurable (Function.uncurry G) (μ.prod μ))
    (h₁ : mixedNormPow μ μ p q G < ∞) (h₂ : mixedNormPow μ μ p q (fun x y ↦ conj (G y x)) < ∞) :
    ∃ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ,
      (∀ f : Lp ℂ 2 μ, (∀ᵐ x ∂μ, Integrable (fun y ↦ G x y * f y) μ) ∧
        T f =ᵐ[μ] fun x ↦ ∫ y, G x y * f y ∂μ) ∧ MemSchatten p T := by
  sorry

end FockHankel
