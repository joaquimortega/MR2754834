/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHankel.CanonicalOperator
public import MarcoMassanedaOrtega.Examples

/-!
# The weights `|z|^m`

For `φ(z) = |z|^m`, `m > 0`, Theorem 5 gives the condition that the introduction of the paper
quotes: the Hankel operator with symbol `ḡ` is in `S^p`, `p > 2`, if and only if `g` is a
polynomial of degree smaller than `m(p-2)/(2p)`. -/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

@[expose] public noncomputable section

namespace FockHankel

/-- For `φ(z) = |z|^m`, `m > 0`, and `p > 2`, the Hankel operator with symbol `ḡ` is in `S^p` if and
only if `g` is a polynomial of degree smaller than `m(p-2)/(2p)`. -/
theorem memSchatten_hankel_rpow_iff {m p : ℝ} (hm : 0 < m) (hp : 2 < p) {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) :
    (∃ T : fockSpace (fun z ↦ ‖z‖ ^ m) →L[ℂ] Lp ℂ 2 (fockMeasure fun z ↦ ‖z‖ ^ m),
        IsHankelOperator (fun z ↦ ‖z‖ ^ m) g T ∧ MemSchatten p T) ↔
      ∃ P : Polynomial ℂ, (∀ z, g z = P.eval z) ∧ (P.natDegree : ℝ) < m * (p - 2) / (2 * p) := by
  sorry

end FockHankel
