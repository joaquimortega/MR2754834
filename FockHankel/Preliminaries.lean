/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHankel.Defs
public import WeightedFock.Weighted

/-!
# Preliminaries (Section 2)

The known estimates that Section 2 of the paper gathers, with constants that depend only on the
doubling constant. Lemmas 2, 4, 5, 6, Proposition 1 and Theorems 1 and 6 come from the formalization
of J. Marzo and J. Ortega-Cerdà, *Pointwise estimates for the Bergman kernel of the weighted Fock
space*, J. Geom. Anal. **19** (2009) (`WeightedFock`). The upper exponent of Lemma 4 is corrected.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

@[expose] public noncomputable section

namespace FockHankel

/-- **Lemma 1** (Christ): the masses of two discs that meet are compared by powers of the quotient
of their radii. -/
theorem lemma1 (Cd : ℝ≥0) :
    ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (x y : ℂ) (r r' : ℝ),
      0 < r' → r' < r → (ball x r ∩ ball y r').Nonempty →
        (μ.real (ball x r) / μ.real (ball y r')) ^ γ ≤ C * (r / r') ∧
          r / r' ≤ C * (μ.real (ball x r) / μ.real (ball y r')) ^ (1 / γ) := by
  sorry

/-- The estimate **(2)**: `ρ` has at most polynomial growth and decay. The exponent of the growth
can be taken smaller than `1`. -/
theorem massRadius_growth {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) :
    ∃ C β γ : ℝ, 0 < C ∧ 0 < β ∧ β < 1 ∧ 0 < γ ∧ ∀ z : ℂ, 1 < ‖z‖ →
      C⁻¹ * (1 / ‖z‖ ^ γ) ≤ massRadius μ z ∧ massRadius μ z ≤ C * ‖z‖ ^ β := by
  sorry

/-- **Lemma 2**: `ρ` is almost constant on the discs `D^r(z)`. -/
theorem lemma2 (Cd : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z ζ : ℂ, ζ ∈ rhoBall μ z r →
      c⁻¹ * massRadius μ ζ ≤ massRadius μ z ∧ massRadius μ z ≤ c * massRadius μ ζ := by
  sorry

/-- **Lemma 3**: `ρ(z)/ρ(ζ) ≲ (|z - ζ|/ρ(ζ))^{1-δ}` if `ζ ∉ D(z)`. -/
theorem lemma3 (Cd : ℝ≥0) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z ζ : ℂ,
      ζ ∉ rhoBall μ z 1 →
        massRadius μ z / massRadius μ ζ ≤ C * (dist z ζ / massRadius μ ζ) ^ (1 - δ) := by
  sorry

/-- **Lemma 4**, with the correct upper exponent `1/δ` in the second part (the paper has `2 - δ`).
-/
theorem lemma4 (Cd : ℝ≥0) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ,
      IsDoublingMeasure μ Cd → ∀ z ζ : ℂ,
        (ζ ∈ rhoBall μ z r → C⁻¹ * (dist z ζ / massRadius μ z) ≤ phiDist μ z ζ ∧
          phiDist μ z ζ ≤ C * (dist z ζ / massRadius μ z)) ∧
        (ζ ∉ rhoBall μ z r → C⁻¹ * (dist z ζ / massRadius μ z) ^ δ ≤ phiDist μ z ζ ∧
          phiDist μ z ζ ≤ C * (dist z ζ / massRadius μ z) ^ (1 / δ)) := by
  sorry

/-- **Lemma 5**, for `dμ` and, as Section 4 uses it, for `ρ⁻² dm`. -/
theorem lemma5 (Cd : ℝ≥0) {ε k : ℝ} (hε : 0 < ε) (hk : 0 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ ζ : ℂ,
      ∫⁻ z, ENNReal.ofReal (dist z ζ ^ k / Real.exp (phiDist μ z ζ ^ ε)) ∂μ ≤
          ENNReal.ofReal (C * massRadius μ ζ ^ k) ∧
        ∫⁻ z, ENNReal.ofReal (dist z ζ ^ k / Real.exp (phiDist μ z ζ ^ ε)) ∂sigmaMeasure μ ≤
          ENNReal.ofReal (C * massRadius μ ζ ^ k) := by
  sorry

/-- **Lemma 6** and the estimate **(3)**:
`|K(z, ζ)| ≃ K(z, z)^{1/2} K(ζ, ζ)^{1/2} ≃ e^{φ(z)+φ(ζ)}/(ρ(z) ρ(ζ))` if `|z - ζ| < α ρ(z)`. For
`z = ζ` this is the estimate on the diagonal. -/
theorem lemma6 (Cd : ℝ≥0) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd → ∀ K, IsBergmanKernel φ K → ∀ z ζ, dist z ζ < α * massRadius μ z →
        C⁻¹ * (Real.sqrt ‖K z z‖ * Real.sqrt ‖K ζ ζ‖) ≤ ‖K z ζ‖ ∧
        ‖K z ζ‖ ≤ Real.sqrt ‖K z z‖ * Real.sqrt ‖K ζ ζ‖ ∧
        C⁻¹ * (Real.exp (φ z + φ ζ) / (massRadius μ z * massRadius μ ζ)) ≤ ‖K z ζ‖ ∧
        ‖K z ζ‖ ≤ C * (Real.exp (φ z + φ ζ) / (massRadius μ z * massRadius μ ζ)) := by
  sorry

/-- [MMO03, Lemma 20] for the exponent `2`: `|f'(z)| ≲ e^{φ(z)} ρ(z)⁻² ‖f‖` if `f ∈ F²_φ` vanishes
at `z`. -/
theorem norm_deriv_le_of_eq_zero (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ (f : ℂ → ℂ) (z : ℂ), MemFock φ 2 f → f z = 0 →
        ENNReal.ofReal ‖deriv f z‖ ≤ ENNReal.ofReal (C * (Real.exp (φ z) / massRadius μ z ^ 2)) *
          eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) 2 volume := by
  sorry

/-- The observation after Lemma 3: the metric `ρ⁻² dz ⊗ dz̄` is comparable to the Bergman metric,
`B(∂/∂z, z) ≃ 1/ρ(z)`. -/
theorem bergmanMetric_comparable (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ K, IsBergmanKernel φ K → ∀ z,
        C⁻¹ * (1 / massRadius μ z) ≤ bergmanMetric φ K z ∧
          bergmanMetric φ K z ≤ C * (1 / massRadius μ z) := by
  sorry

end FockHankel
