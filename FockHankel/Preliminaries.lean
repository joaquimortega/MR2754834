/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHankel.Defs
public import WeightedFock.Weighted
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Preliminaries (Section 2)

The known estimates that Section 2 of the paper gathers, with constants that depend only on the
doubling constant. Lemmas 2, 4, 5, 6, Proposition 1 and Theorems 1 and 6 come from the formalization
of J. Marzo and J. Ortega-Cerdà, *Pointwise estimates for the Bergman kernel of the weighted Fock
space*, J. Geom. Anal. **19** (2009) (`WeightedFock`). The upper exponent of Lemma 4 is corrected.
The two results that are proved here are the estimate of `f'(z)` for `f ∈ F²_φ` with `f(z) = 0`
(`norm_deriv_le_of_eq_zero`) and the comparison of the Bergman metric with `1/ρ`
(`bergmanMetric_comparable`).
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
  obtain ⟨γ, A, h1, -, h2, H⟩ := MMO.lemma1 Cd
  exact ⟨γ, A, h1, by linarith, fun μ hμ x y r r' h h' hn ↦ H μ hμ x y r r' h h'.le hn⟩

/-- The estimate **(2)**: `ρ` has at most polynomial growth and decay. The exponent of the growth
can be taken smaller than `1`. -/
theorem massRadius_growth {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) :
    ∃ C β γ : ℝ, 0 < C ∧ 0 < β ∧ β < 1 ∧ 0 < γ ∧ ∀ z : ℂ, 1 < ‖z‖ →
      C⁻¹ * (1 / ‖z‖ ^ γ) ≤ massRadius μ z ∧ massRadius μ z ≤ C * ‖z‖ ^ β := by
  obtain ⟨C, η, β, h1, h2, h3, h4, H⟩ := MMO.remark1_five hμ
  refine ⟨C, β, η, h1, h3, h4, h2, fun z hz ↦ ?_⟩
  rw [one_div, ← Real.rpow_neg (norm_nonneg z)]
  exact H z hz

/-- **Lemma 2**: `ρ` is almost constant on the discs `D^r(z)`. -/
theorem lemma2 (Cd : ℝ≥0) (r : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z ζ : ℂ, ζ ∈ rhoBall μ z r →
      c⁻¹ * massRadius μ ζ ≤ massRadius μ z ∧ massRadius μ z ≤ c * massRadius μ ζ := by
  obtain ⟨A, γ, hA, _, H⟩ := MMO.corollary3 Cd
  have hm : (0 : ℝ) < max r 1 := lt_max_of_lt_right one_pos
  refine ⟨A * (max r 1) ^ γ, by positivity, fun μ hμ z ζ h ↦ ?_⟩
  have hz := hμ.massRadius_pos z
  have hζ := hμ.massRadius_pos ζ
  have h' : dist z ζ ≤ max r 1 * massRadius μ z := by
    rw [dist_comm]
    exact (mem_ball.1 h).le.trans (by gcongr; exact le_max_left _ _)
  obtain ⟨a, b⟩ := H μ hμ z ζ _ (le_max_right _ _) h'
  rw [le_div_iff₀ hζ] at a
  rw [div_le_iff₀ hζ] at b
  exact ⟨by rwa [mul_inv, ← Real.rpow_neg hm.le], b⟩

/-- **Lemma 3**: `ρ(z)/ρ(ζ) ≲ (|z - ζ|/ρ(ζ))^{1-δ}` if `ζ ∉ D(z)`. -/
theorem lemma3 (Cd : ℝ≥0) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z ζ : ℂ,
      ζ ∉ rhoBall μ z 1 →
        massRadius μ z / massRadius μ ζ ≤ C * (dist z ζ / massRadius μ ζ) ^ (1 - δ) := by
  obtain ⟨A, δ, h1, h2, h3, H⟩ := MMO.lemma2 Cd
  exact ⟨δ, A, h2, h3, h1, fun μ hμ z ζ h ↦ H μ hμ z ζ
    (by simpa [rhoBall, dist_comm] using h)⟩

/-- **Lemma 4**, with the correct upper exponent `1/δ` in the second part (the paper has
`2 - δ`). -/
theorem lemma4 (Cd : ℝ≥0) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ,
      IsDoublingMeasure μ Cd → ∀ z ζ : ℂ,
        (ζ ∈ rhoBall μ z r → C⁻¹ * (dist z ζ / massRadius μ z) ≤ phiDist μ z ζ ∧
          phiDist μ z ζ ≤ C * (dist z ζ / massRadius μ z)) ∧
        (ζ ∉ rhoBall μ z r → C⁻¹ * (dist z ζ / massRadius μ z) ^ δ ≤ phiDist μ z ζ ∧
          phiDist μ z ζ ≤ C * (dist z ζ / massRadius μ z) ^ (1 / δ)) := by
  obtain ⟨δ, h1, h2, H⟩ := WeightedFock.lemma2_6_far Cd
  refine ⟨δ, h1, h2, fun r hr ↦ ?_⟩
  obtain ⟨C₁, hC₁, H₁⟩ := WeightedFock.lemma2_6_near Cd r
  obtain ⟨C₂, hC₂, H₂⟩ := H (r / 2) (by positivity)
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun μ hμ z ζ ↦ ?_⟩
  have hρ := hμ.massRadius_pos z
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hd : dist z ζ ≤ r * massRadius μ z := by
      rw [dist_comm]
      exact (mem_ball.1 h).le
    obtain ⟨a, b⟩ := H₁ μ hμ z ζ hd
    exact ⟨le_trans (by gcongr; exact le_max_left _ _) a,
      b.trans (by gcongr; exact le_max_left _ _)⟩
  · have hd : r / 2 * massRadius μ z < dist z ζ := by
      simp only [rhoBall, mem_ball, not_lt, dist_comm ζ z] at h
      nlinarith
    obtain ⟨a, b⟩ := H₂ μ hμ z ζ hd
    exact ⟨le_trans (by gcongr; exact le_max_right _ _) a,
      b.trans (by gcongr; exact le_max_right _ _)⟩

/-- **Lemma 5**, for `dμ` and, as Section 4 uses it, for `ρ⁻² dm`. -/
theorem lemma5 (Cd : ℝ≥0) {ε k : ℝ} (hε : 0 < ε) (hk : 0 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ ζ : ℂ,
      ∫⁻ z, ENNReal.ofReal (dist z ζ ^ k / Real.exp (phiDist μ z ζ ^ ε)) ∂μ ≤
          ENNReal.ofReal (C * massRadius μ ζ ^ k) ∧
        ∫⁻ z, ENNReal.ofReal (dist z ζ ^ k / Real.exp (phiDist μ z ζ ^ ε)) ∂sigmaMeasure μ ≤
          ENNReal.ofReal (C * massRadius μ ζ ^ k) := by
  obtain ⟨C, hC, H⟩ := WeightedFock.lemma2_7 Cd hε one_pos hk
  refine ⟨C, hC, fun μ hμ ζ ↦ ?_⟩
  simpa only [one_mul, Real.exp_neg, ← div_eq_mul_inv] using H μ hμ ζ

/-- The estimate on the diagonal for the square root of the kernel:
`K(z, z)^{1/2} ≃ e^{φ(z)}/ρ(z)`. -/
private theorem sqrt_norm_self_comparable (Cd : ℝ≥0) :
    ∃ D : ℝ, 0 < D ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ K, IsBergmanKernel φ K → ∀ z,
        Real.exp (φ z) / (D * massRadius μ z) ≤ Real.sqrt ‖K z z‖ ∧
          Real.sqrt ‖K z z‖ ≤ D * (Real.exp (φ z) / massRadius μ z) := by
  obtain ⟨D, hD, hdiag⟩ := WeightedFock.proposition2_10 Cd
  refine ⟨Real.sqrt D, Real.sqrt_pos.2 hD, fun φ μ hφ hd K hK z ↦ ?_⟩
  have hρ := (hφ.isDoublingMeasure hd).massRadius_pos z
  have e : Real.exp (2 * φ z) / massRadius μ z ^ 2 = (Real.exp (φ z) / massRadius μ z) ^ 2 := by
    rw [div_pow, ← Real.exp_natCast_mul]
    norm_num
  constructor
  · have h := Real.sqrt_le_sqrt (hdiag φ μ hφ hd K hK z).1
    rw [e, Real.sqrt_mul (inv_nonneg.2 hD.le), Real.sqrt_inv,
      Real.sqrt_sq (by positivity)] at h
    exact (by ring : _ = _).trans_le h
  · have h := Real.sqrt_le_sqrt (hdiag φ μ hφ hd K hK z).2
    rwa [e, Real.sqrt_mul hD.le, Real.sqrt_sq (by positivity)] at h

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
  obtain ⟨α, c, hα, hc, hlow⟩ := WeightedFock.proposition2_11_lower Cd
  obtain ⟨E, hE, hdiag⟩ := sqrt_norm_self_comparable Cd
  set D := E ^ 2 with hDdef
  have hD : 0 < D := pow_pos hE 2
  refine ⟨α, max (max D (D / c)) c⁻¹, hα, lt_max_of_lt_right (inv_pos.2 hc),
    fun φ μ hφ hd K hK z ζ hzζ ↦ ?_⟩
  have hμ := hφ.isDoublingMeasure hd
  have hz := hμ.massRadius_pos z
  have hζ := hμ.massRadius_pos ζ
  set Q := Real.exp (φ z + φ ζ) / (massRadius μ z * massRadius μ ζ) with hQ
  have hQ0 : 0 < Q := by positivity
  have hprod : Real.sqrt ‖K z z‖ * Real.sqrt ‖K ζ ζ‖ ≤ D * Q := by
    refine (mul_le_mul (hdiag φ μ hφ hd K hK z).2 (hdiag φ μ hφ hd K hK ζ).2 (Real.sqrt_nonneg _)
      (by positivity)).trans_eq ?_
    rw [mul_mul_mul_comm, ← sq, ← hDdef, hQ, Real.exp_add, div_mul_div_comm]
  have hlo : c * Q ≤ ‖K z ζ‖ := hlow φ μ hφ hd K hK z ζ hzζ
  have hCS : ‖K z ζ‖ ≤ Real.sqrt ‖K z z‖ * Real.sqrt ‖K ζ ζ‖ := by
    have h := hK.norm_sq_le (hK.memFock z) ζ
    have hI : ∫ w, ‖conj (K z w)‖ ^ 2 * Real.exp (-2 * φ w) = ‖K z z‖ := by
      simp only [RCLike.norm_conj]
      rw [hK.self_eq_integral z, norm_real, Real.norm_of_nonneg]
      exact integral_nonneg fun _ ↦ by positivity
    rw [hI, RCLike.norm_conj] at h
    rw [mul_comm, ← Real.sqrt_mul (norm_nonneg _)]
    exact Real.le_sqrt_of_sq_le h
  set C := max (max D (D / c)) c⁻¹
  have hC1 : D / c ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC2 : D ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC0 : 0 < C := lt_max_of_lt_right (inv_pos.2 hc)
  refine ⟨?_, hCS, ?_, ?_⟩
  · rw [inv_mul_le_iff₀ hC0]
    calc Real.sqrt ‖K z z‖ * Real.sqrt ‖K ζ ζ‖ ≤ D * Q := hprod
      _ = D / c * (c * Q) := by field_simp
      _ ≤ C * ‖K z ζ‖ := mul_le_mul hC1 hlo (by positivity) hC0.le
  · have hcC : C⁻¹ ≤ c := inv_le_of_inv_le₀ hc (le_max_right _ _)
    exact (mul_le_mul_of_nonneg_right hcC hQ0.le).trans hlo
  · exact hCS.trans (hprod.trans (mul_le_mul_of_nonneg_right hC2 hQ0.le))

/-- If `f(z) = 0`, then the weighted `L²` norm of the difference quotient `f(w)/(w - z)` on the
annulus `D(z) \ D^{1/2}(z)` is at most `2 ‖f‖/ρ(z)`. -/
private theorem setLIntegral_annulus_dslope_le {φ : ℂ → ℝ} {μ : Measure ℂ} {f : ℂ → ℂ} {z : ℂ}
    (hρ : 0 < massRadius μ z) (h0 : f z = 0)
    (hm : AEStronglyMeasurable (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) volume) :
    ∫⁻ w in rhoBall μ z 1 \ rhoBall μ z (1 / 2),
        ENNReal.ofReal (‖dslope f z w‖ ^ 2 * Real.exp (-2 * φ w)) ≤
      ENNReal.ofReal (4 / massRadius μ z ^ 2) *
        eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) 2 volume ^ 2 := by
  set ρ := massRadius μ z
  have hpt : ∀ w ∈ rhoBall μ z 1 \ rhoBall μ z (1 / 2),
      ENNReal.ofReal (‖dslope f z w‖ ^ 2 * Real.exp (-2 * φ w)) ≤
        ENNReal.ofReal (4 / ρ ^ 2) * ‖f w * (Real.exp (-φ w) : ℂ)‖ₑ ^ 2 := by
    intro w hw
    have hdist : 1 / 2 * ρ ≤ dist w z := by
      have := hw.2
      rw [rhoBall, mem_ball, not_lt] at this
      exact this
    have hwz : w ≠ z := by
      rintro rfl
      rw [dist_self] at hdist
      linarith
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hb : ‖dslope f z w‖ ≤ 2 / ρ * ‖f w‖ := by
      rw [dslope_of_ne _ hwz, slope_def_module, h0, sub_zero, norm_smul, norm_inv]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [← dist_eq_norm, inv_le_comm₀ (dist_pos.2 hwz) (by positivity), inv_div]
      linarith
    have he : Real.exp (-2 * φ w) = Real.exp (-φ w) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      ring_nf
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, he]
    calc ‖dslope f z w‖ ^ 2 * Real.exp (-φ w) ^ 2
        ≤ (2 / ρ * ‖f w‖) ^ 2 * Real.exp (-φ w) ^ 2 := by gcongr
      _ = 4 / ρ ^ 2 * (‖f w‖ * Real.exp (-φ w)) ^ 2 := by ring
  refine (setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr
  exact (setLIntegral_le_lintegral _ _).trans_eq (TauCeti.eLpNorm_two_sq_eq_lintegral hm).symm

/-- [MMO03, Lemma 20] for the exponent `2`: `|f'(z)| ≲ e^{φ(z)} ρ(z)⁻² ‖f‖` if `f ∈ F²_φ` vanishes
at `z`. -/
theorem norm_deriv_le_of_eq_zero (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ (f : ℂ → ℂ) (z : ℂ), MemFock φ 2 f → f z = 0 →
        ENNReal.ofReal ‖deriv f z‖ ≤ ENNReal.ofReal (C * (Real.exp (φ z) / massRadius μ z ^ 2)) *
          eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) 2 volume := by
  obtain ⟨C, hC, H⟩ := WeightedFock.lemma2_8c Cd one_pos (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨2 * Real.sqrt C, by positivity, fun φ μ hφ hd f z hf h0 ↦ ?_⟩
  have hρ := (hφ.isDoublingMeasure hd).massRadius_pos z
  set ρ := massRadius μ z with hρdef
  have hd' : Differentiable ℂ (dslope f z) := fun w ↦
    ((hf.1.analyticAt w).dslope z).differentiableAt
  have h1 := H φ μ hφ hd (dslope f z) z hd'.differentiableOn
  rw [dslope_same] at h1
  set N := eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) 2 volume with hN
  have h2 := setLIntegral_annulus_dslope_le (φ := φ) hρ h0 hf.2.aestronglyMeasurable
  rw [← hN, ← hρdef] at h2
  have h3 := h1.trans (mul_le_mul_right h2 _)
  have hE : ENNReal.ofReal (‖deriv f z‖ ^ 2 * Real.exp (-2 * φ z)) =
      ENNReal.ofReal (‖deriv f z‖ * Real.exp (-φ z)) ^ 2 := by
    rw [← ENNReal.ofReal_pow (by positivity), mul_pow, ← Real.exp_natCast_mul]
    ring_nf
  have hR : ENNReal.ofReal (C / ρ ^ 2) * (ENNReal.ofReal (4 / ρ ^ 2) * N ^ 2) =
      (ENNReal.ofReal (2 * Real.sqrt C / ρ ^ 2) * N) ^ 2 := by
    rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [div_pow, mul_pow, Real.sq_sqrt hC.le]
    ring
  rw [← hρdef, hE, hR] at h3
  have h4 := (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h3
  have h5 := mul_le_mul_right h4 (ENNReal.ofReal (Real.exp (φ z)))
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc (ENNReal.ofReal _),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le] at h5
  have e1 : Real.exp (φ z) * (‖deriv f z‖ * Real.exp (-φ z)) = ‖deriv f z‖ := by
    rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have e2 : Real.exp (φ z) * (2 * Real.sqrt C / ρ ^ 2) =
      2 * Real.sqrt C * (Real.exp (φ z) / ρ ^ 2) := by ring
  rwa [e1, e2] at h5

/-- A test function for the Bergman metric: the normalization of `ζ ↦ (ζ - z) k_z(ζ)` has norm `1`,
vanishes at `z` and has derivative at least `K(z, z)^{1/2}/(C ρ(z))` there. -/
private theorem exists_le_norm_deriv_of_eq_zero (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ K, IsBergmanKernel φ K → ∀ z, 0 < Real.sqrt ‖K z z‖ →
        ∃ f : ℂ → ℂ, MemFock φ 2 f ∧ f z = 0 ∧
          eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) 2 volume = 1 ∧
          (C * massRadius μ z)⁻¹ * Real.sqrt ‖K z z‖ ≤ ‖deriv f z‖ := by
  obtain ⟨E, hE, htest⟩ := WeightedFock.eLpNorm_testSolution Cd
  refine ⟨E, hE, fun φ μ hφ hd K hK z hsq0 ↦ ?_⟩
  have hρ := (hφ.isDoublingMeasure hd).massRadius_pos z
  set ρ := massRadius μ z with hρdef
  obtain ⟨hlo, hhi⟩ := htest φ μ hφ hd K hK z
  set N := eLpNorm (fun ζ ↦ testSolution K z ζ * (Real.exp (-φ ζ) : ℂ)) 2 volume with hN
  have hNtop : N ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hhi
  have hN0 : 0 < N.toReal := by
    refine ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le ?_ hlo)) hNtop
    rw [← hρdef, ENNReal.ofReal_pos]
    positivity
  have hNle : N.toReal ≤ E * ρ := ENNReal.toReal_le_of_le_ofReal (by positivity) hhi
  have hk := (memFock_normKernel hφ hK z).1
  set f : ℂ → ℂ := fun ζ ↦ (N.toReal : ℂ)⁻¹ * ((ζ - z) * normKernel K z ζ) with hf
  have hfd : Differentiable ℂ f :=
    ((differentiable_id.sub_const z).mul hk.1).const_mul _
  have hnorm : ∀ ζ, ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ =
      ‖((N.toReal)⁻¹ : ℝ) • (testSolution K z ζ * (Real.exp (-φ ζ) : ℂ))‖ := by
    intro ζ
    simp only [hf, testSolution, norm_mul, norm_smul, norm_inv, RCLike.norm_conj, norm_real,
      Real.norm_eq_abs]
    ring
  have hmem := (isCanonicalSolution_testSolution hφ hK z).memLp
  have hfm : AEStronglyMeasurable (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) volume := by
    have := hφ.continuous
    have := hfd.continuous
    exact Continuous.aestronglyMeasurable (by fun_prop)
  have h1 : eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) 2 volume = 1 := by
    rw [eLpNorm_congr_norm_ae (g := ((N.toReal)⁻¹ : ℝ) •
        fun ζ ↦ testSolution K z ζ * (Real.exp (-φ ζ) : ℂ)) hfm
        (hmem.aestronglyMeasurable.const_smul _) (.of_forall hnorm),
      eLpNorm_const_smul, ← hN, Real.eNorm_eq_ofReal (by positivity),
      ENNReal.ofReal_inv_of_pos hN0, ENNReal.ofReal_toReal hNtop]
    exact ENNReal.inv_mul_cancel (fun h ↦ by simp [h] at hN0) hNtop
  have hderiv : deriv f z = (N.toReal : ℂ)⁻¹ * normKernel K z z := by
    have h := (((hasDerivAt_id z).sub_const z).mul
      (hk.1 z).hasDerivAt).const_mul (N.toReal : ℂ)⁻¹
    simpa [hf, Pi.mul_def] using h.deriv
  have hkz : ‖normKernel K z z‖ = Real.sqrt ‖K z z‖ := by
    rw [normKernel, norm_div, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_eq_iff hsq0.ne', Real.mul_self_sqrt (norm_nonneg _)]
  refine ⟨f, ⟨hfd, (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (h1 ▸ ENNReal.one_lt_top)⟩,
    by simp [hf], h1, ?_⟩
  rw [hderiv, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hN0.le, hkz]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ hN0 hNle)
    (Real.sqrt_nonneg _)

/-- The observation after Lemma 3: the metric `ρ⁻² dz ⊗ dz̄` is comparable to the Bergman metric,
`B(∂/∂z, z) ≃ 1/ρ(z)`. -/
theorem bergmanMetric_comparable (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ K, IsBergmanKernel φ K → ∀ z,
        C⁻¹ * (1 / massRadius μ z) ≤ bergmanMetric φ K z ∧
          bergmanMetric φ K z ≤ C * (1 / massRadius μ z) := by
  obtain ⟨A, hA, hder⟩ := FockHankel.norm_deriv_le_of_eq_zero Cd
  obtain ⟨D, hD, hdiag⟩ := sqrt_norm_self_comparable Cd
  obtain ⟨E, hE, htest⟩ := exists_le_norm_deriv_of_eq_zero Cd
  refine ⟨max E (A * D), lt_max_of_lt_left hE, fun φ μ hφ hd K hK z ↦ ?_⟩
  have hρ := (hφ.isDoublingMeasure hd).massRadius_pos z
  set ρ := massRadius μ z with hρdef
  have hsq : Real.exp (φ z) / (D * ρ) ≤ Real.sqrt ‖K z z‖ := (hdiag φ μ hφ hd K hK z).1
  have hsq0 : 0 < Real.sqrt ‖K z z‖ := lt_of_lt_of_le (by positivity) hsq
  -- the upper estimate for each admissible function
  have hup : ∀ t ∈ {t : ℝ | ∃ f, MemFock φ 2 f ∧ f z = 0 ∧
      eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) 2 volume = 1 ∧ ‖deriv f z‖ = t},
      t ≤ A * (Real.exp (φ z) / ρ ^ 2) := by
    rintro t ⟨f, hf, h0, h1, rfl⟩
    have h := hder φ μ hφ hd f z hf h0
    rw [h1, mul_one, ← hρdef] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  refine ⟨?_, ?_⟩
  · obtain ⟨f, hf, h0, h1, h2⟩ := htest φ μ hφ hd K hK z hsq0
    rw [← hρdef] at h2
    rw [bergmanMetric, le_div_iff₀ hsq0]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hsq0.le)
      (h2.trans (le_csSup ⟨_, hup⟩ ⟨f, hf, h0, h1, rfl⟩))
    rw [one_div, ← mul_inv]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right (le_max_left _ _) hρ.le)
  · rw [bergmanMetric, div_le_iff₀ hsq0]
    refine Real.sSup_le (fun t ht ↦ (hup t ht).trans ?_) (by positivity)
    calc A * (Real.exp (φ z) / ρ ^ 2)
        = A * D * (1 / ρ) * (Real.exp (φ z) / (D * ρ)) := by field_simp
      _ ≤ max E (A * D) * (1 / ρ) * Real.sqrt ‖K z z‖ := by
          gcongr
          exact le_max_right _ _

end FockHankel
