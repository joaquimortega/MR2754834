/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Dbar.Hormander
public import AnalysisToolkit.Dbar.Duality
import TauCeti.Analysis.Calculus.ContDiff.Indicator
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Hörmander's theorem for a weight with `Δφ ≥ 0` (Theorem 2)

The toolkit proves Hörmander's theorem in one variable when a *positive* continuous function lies
below `∂∂̄ψ`. Theorem 2 of the paper assumes only `Δφ ≥ 0`: the same duality argument is run with
the weight `√(Δφ/2) e^{φ}`, which may vanish; where it does, `f` vanishes almost everywhere.

The private declarations of the first part of this file are copied from
`AnalysisToolkit/Dbar/Duality.lean` and `AnalysisToolkit/Dbar/Hormander.lean` (same author,
Apache-2.0), where they are private.
-/

open MeasureTheory Set Complex TopologicalSpace AnalysisToolkit
open scoped ENNReal ComplexConjugate Distributions InnerProductSpace

@[expose] public noncomputable section

namespace FockHankel

variable {Ω : Opens ℂ} {a b : ℂ → ℂ}

/-! ### Copied from `AnalysisToolkit/Dbar/Duality.lean` -/

private theorem memLp_two_mul (ha : ContinuousOn a Ω) {β : ℂ → ℂ} (hβ : Continuous β)
    (hc : HasCompactSupport β) (hs : tsupport β ⊆ Ω) :
    MemLp (fun z ↦ a z * β z) 2 (volume.restrict Ω) :=
  ((ha.mul hβ.continuousOn).continuous_of_tsupport_subset Ω.isOpen
    (tsupport_mul_subset_right.trans hs)).memLp_of_hasCompactSupport hc.mul_left

private theorem memLp_two_mul_test (ha : ContinuousOn a Ω) (γ : 𝓓(Ω, ℂ)) :
    MemLp (fun z ↦ a z * γ z) 2 (volume.restrict Ω) :=
  memLp_two_mul ha γ.continuous γ.hasCompactSupport γ.tsupport_subset

private theorem memLp_two_mul_dbar_test (ha : ContinuousOn a Ω) (γ : 𝓓(Ω, ℂ)) :
    MemLp (fun z ↦ a z * dbar γ z) 2 (volume.restrict Ω) := by
  have hγ : ContDiff ℝ 2 γ := γ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  exact memLp_two_mul ha (continuous_dbar (hγ.of_le one_le_two))
    (hasCompactSupport_dbar γ.hasCompactSupport)
    ((tsupport_dbar_subset γ).trans γ.tsupport_subset)

/-- The operator `γ ↦ a γ` from the test functions on `Ω` to `L²(Ω)`. -/
private noncomputable def mulTest (ha : ContinuousOn a Ω) :
    𝓓(Ω, ℂ) →ₗ[ℂ] Lp ℂ 2 (volume.restrict (Ω : Set ℂ)) where
  toFun γ := (memLp_two_mul_test ha γ).toLp
  map_add' γ₁ γ₂ := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (.of_forall fun z ↦ mul_add _ _ _)
  map_smul' c γ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_forall fun z ↦ mul_left_comm _ _ _)

/-- The operator `γ ↦ a ∂̄γ` from the test functions on `Ω` to `L²(Ω)`. -/
private noncomputable def mulDbarTest (ha : ContinuousOn a Ω) :
    𝓓(Ω, ℂ) →ₗ[ℂ] Lp ℂ 2 (volume.restrict (Ω : Set ℂ)) where
  toFun γ := (memLp_two_mul_dbar_test ha γ).toLp
  map_add' γ₁ γ₂ := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (.of_forall fun z ↦ ?_)
    have h (γ : 𝓓(Ω, ℂ)) : DifferentiableAt ℝ γ z := γ.contDiff.differentiable (by simp) z
    change a z * dbar (fun w ↦ γ₁ w + γ₂ w) z = a z * dbar γ₁ z + a z * dbar γ₂ z
    rw [dbar_add (h γ₁) (h γ₂), mul_add]
  map_smul' c γ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (.of_forall fun z ↦ ?_)
    change a z * dbar (fun w ↦ c * γ w) z = c * (a z * dbar γ z)
    rw [dbar_const_mul, mul_left_comm]

private theorem coeFn_mulTest (ha : ContinuousOn a Ω) (γ : 𝓓(Ω, ℂ)) :
    mulTest ha γ =ᵐ[volume.restrict Ω] fun z ↦ a z * γ z :=
  (memLp_two_mul_test ha γ).coeFn_toLp

private theorem coeFn_mulDbarTest (ha : ContinuousOn a Ω) (γ : 𝓓(Ω, ℂ)) :
    mulDbarTest ha γ =ᵐ[volume.restrict Ω] fun z ↦ a z * dbar γ z :=
  (memLp_two_mul_dbar_test ha γ).coeFn_toLp

/-- The solution of the duality problem in normalized form: if `‖b γ‖ ≤ ‖a ∂̄γ‖` in `L²(Ω)` for all
test functions `γ`, then for `f ∈ L²(Ω)` there is `u` with `‖u‖ ≤ ‖f‖` and `∂̄(a u) = b f`. -/
private theorem exists_solution_of_norm_le (ha : ContinuousOn a Ω) (hb : ContinuousOn b Ω)
    (hab : ∀ γ : 𝓓(Ω, ℂ), eLpNorm (fun z ↦ b z * γ z) 2 (volume.restrict Ω) ≤
      eLpNorm (fun z ↦ a z * dbar γ z) 2 (volume.restrict Ω))
    {f : ℂ → ℂ} (hf : MemLp f 2 (volume.restrict Ω)) :
    ∃ u : ℂ → ℂ, MemLp u 2 (volume.restrict Ω) ∧
      eLpNorm u 2 (volume.restrict Ω) ≤ eLpNorm f 2 (volume.restrict Ω) ∧
      ∀ γ : 𝓓(Ω, ℂ), ∫ z in Ω, a z * u z * dbar γ z = -∫ z in Ω, b z * f z * γ z := by
  -- The solution is `u = -conj u₀`, where `⟪u₀, a ∂̄γ⟫ = ⟪conj f, b γ⟫` for all `γ`.
  have hf' : MemLp (fun z ↦ conj (f z)) 2 (volume.restrict Ω) := hf.star
  set F := hf'.toLp
  obtain ⟨u₀, hu₀, hu⟩ := exists_inner_eq_of_norm_le (mulDbarTest ha)
    ((innerₛₗ ℂ F).comp (mulTest hb)) (norm_nonneg F) fun γ ↦ by
      refine (norm_inner_le_norm F (mulTest hb γ)).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      simp only [mulTest, mulDbarTest, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp]
      exact ENNReal.toReal_mono (memLp_two_mul_dbar_test ha γ).eLpNorm_ne_top (hab γ)
  have hum : MemLp (fun z ↦ -conj (u₀ z)) 2 (volume.restrict Ω) := (Lp.memLp u₀).star.neg
  refine ⟨_, hum, ?_, fun γ ↦ ?_⟩
  · calc eLpNorm (fun z ↦ -conj (u₀ z)) 2 (volume.restrict Ω)
        = eLpNorm (conj (u₀ : ℂ → ℂ)) 2 (volume.restrict Ω) := eLpNorm_neg _ _ _
      _ = eLpNorm u₀ 2 (volume.restrict Ω) := eLpNorm_conj _ _ _
      _ ≤ eLpNorm (conj f) 2 (volume.restrict Ω) := by
        rw [Lp.norm_def, Lp.norm_toLp] at hu₀
        exact (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _) hf'.eLpNorm_ne_top).1 hu₀
      _ = eLpNorm f 2 (volume.restrict Ω) := eLpNorm_conj _ _ _
  have h := hu γ
  rw [LinearMap.comp_apply, innerₛₗ_apply_apply, L2.inner_def, L2.inner_def] at h
  have e₁ : ∫ z in Ω, ⟪F z, mulTest hb γ z⟫_ℂ = ∫ z in Ω, b z * f z * γ z := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulTest hb γ, hf'.coeFn_toLp] with z hz hz'
    rw [hz, hz', RCLike.inner_apply, conj_conj]
    ring
  have e₂ : ∫ z in Ω, ⟪u₀ z, mulDbarTest ha γ z⟫_ℂ =
      ∫ z in Ω, a z * dbar γ z * conj (u₀ z) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulDbarTest ha γ] with z hz
    rw [hz, RCLike.inner_apply]
  rw [← e₁, h, e₂, ← integral_neg]
  congr 1 with z
  ring

/-! ### Copied from `AnalysisToolkit/Dbar/Hormander.lean` -/

section

variable {Ω : Set ℂ} {ψ : ℂ → ℝ} {γ : ℂ → ℂ}

/-- A function continuous on the open set `Ω` and vanishing off the support of a compactly supported
`γ` with `tsupport γ ⊆ Ω` is integrable. -/
private theorem integrable_of_continuousOn_tsupport (hΩ : IsOpen Ω) (hc : HasCompactSupport γ)
    (hs : tsupport γ ⊆ Ω) {h : ℂ → ℝ} (hh : ContinuousOn h Ω) (h0 : ∀ z ∉ tsupport γ, h z = 0) :
    Integrable h := by
  have hsupp : tsupport h ⊆ tsupport γ :=
    closure_minimal (fun z hz ↦ by_contra fun h' ↦ hz (h0 z h')) (isClosed_tsupport γ)
  exact ((contDiffOn_zero (𝕜 := ℝ).2 hh).contDiff_of_tsupport_subset hΩ
    (hsupp.trans hs)).continuous.integrable_of_hasCompactSupport
    (hc.mono' ((subset_tsupport h).trans hsupp))

private theorem integrable_norm_dbar_sq_mul_exp (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω)
    (hγ : ContDiff ℝ 2 γ) (hc : HasCompactSupport γ) (hs : tsupport γ ⊆ Ω) :
    Integrable fun z ↦ ‖dbar γ z‖ ^ 2 * Real.exp (ψ z) :=
  integrable_of_continuousOn_tsupport hΩ hc hs
    (((continuous_dbar (hγ.of_le one_le_two)).norm.pow 2).continuousOn.mul hψ.rexp)
    fun z hz ↦ by simp [dbar_eq_zero_of_notMem_tsupport hz]

private theorem integrable_ddbar_mul_norm_sq_mul_exp (hΩ : IsOpen Ω) (hψ : ContDiffOn ℝ 2 ψ Ω)
    (hγ : ContDiff ℝ 2 γ) (hc : HasCompactSupport γ) (hs : tsupport γ ⊆ Ω) :
    Integrable fun z ↦ ddbar ψ z * ‖γ z‖ ^ 2 * Real.exp (ψ z) :=
  integrable_of_continuousOn_tsupport hΩ hc hs
    (((continuousOn_ddbar hΩ hψ).mul (hγ.continuous.norm.pow 2).continuousOn).mul
      hψ.continuousOn.rexp)
    fun z hz ↦ by simp [image_eq_zero_of_notMem_tsupport hz]

end

/-! ### Theorem 2 -/

variable {φ : ℂ → ℝ}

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
  lift Ω to Opens ℂ using hΩ
  have hΩ : IsOpen (Ω : Set ℂ) := Ω.isOpen
  have hm : MeasurableSet (Ω : Set ℂ) := hΩ.measurableSet
  set ψ : ℂ → ℝ := fun z ↦ 2 * φ z
  have hψ : ContDiffOn ℝ 2 ψ Ω := contDiffOn_const.mul hφ
  have hdd : ∀ z ∈ (Ω : Set ℂ), ddbar ψ z = Laplacian.laplacian φ z / 2 := fun z hz ↦ by
    have h := InnerProductSpace.laplacian_smul (𝕜 := ℝ) (2 : ℝ)
      (hφ.contDiffAt (hΩ.mem_nhds hz))
    have e : ψ = (2 : ℝ) • φ := rfl
    simp only [ddbar, e, h, smul_eq_mul]
    ring
  have hΔc : ContinuousOn (Laplacian.laplacian φ) Ω := hφ.continuousOn_laplacian hΩ
  have hφc : ContinuousOn φ Ω := hφ.continuousOn
  set a : ℂ → ℂ := fun z ↦ (Real.exp (φ z) : ℂ)
  set b : ℂ → ℂ := fun z ↦ ((√(Laplacian.laplacian φ z / 2) * Real.exp (φ z) : ℝ) : ℂ)
  have ha : ContinuousOn a Ω := continuous_ofReal.comp_continuousOn hφc.rexp
  have hb : ContinuousOn b Ω :=
    continuous_ofReal.comp_continuousOn ((hΔc.div_const 2).sqrt.mul hφc.rexp)
  have hexp (z : ℂ) : Real.exp (ψ z) = Real.exp (φ z) ^ 2 := by
    rw [sq, ← Real.exp_add, ← two_mul]
  have hsqa (z x : ℂ) : ‖a z * x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2 * Real.exp (ψ z)) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_mul, norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, hexp, mul_pow, mul_comm]
  have hsqb (z : ℂ) (hz : z ∈ (Ω : Set ℂ)) (x : ℂ) :
      ‖b z * x‖ₑ ^ 2 = ENNReal.ofReal (ddbar ψ z * ‖x‖ ^ 2 * Real.exp (ψ z)) := by
    have h0 : 0 ≤ Laplacian.laplacian φ z / 2 := div_nonneg (hΔ z hz) two_pos.le
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_mul, norm_real,
      Real.norm_of_nonneg (by positivity), hexp, hdd z hz, mul_pow, mul_pow, Real.sq_sqrt h0]
    ring_nf
  have hab : ∀ γ : 𝓓(Ω, ℂ), eLpNorm (fun z ↦ b z * γ z) 2 (volume.restrict Ω) ≤
      eLpNorm (fun z ↦ a z * dbar γ z) 2 (volume.restrict Ω) := fun γ ↦ by
    have h₁ := memLp_two_mul_dbar_test ha γ
    have h₂ := memLp_two_mul_test hb γ
    have hγ : ContDiff ℝ 2 γ := γ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
    have hc := γ.hasCompactSupport
    have hs := γ.tsupport_subset
    have hi₁ := integrable_ddbar_mul_norm_sq_mul_exp hΩ hψ hγ hc hs
    have hi₂ := integrable_norm_dbar_sq_mul_exp hΩ hψ.continuousOn hγ hc hs
    have hnn (z : ℂ) : 0 ≤ ddbar ψ z * ‖γ z‖ ^ 2 * Real.exp (ψ z) := by
      by_cases hz : z ∈ (Ω : Set ℂ)
      · have : 0 ≤ ddbar ψ z := hdd z hz ▸ div_nonneg (hΔ z hz) two_pos.le
        positivity
      · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hs h)]
    rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, TauCeti.eLpNorm_two_sq_eq_lintegral
      h₂.aestronglyMeasurable, TauCeti.eLpNorm_two_sq_eq_lintegral h₁.aestronglyMeasurable,
      setLIntegral_congr_fun hm fun z hz ↦ hsqb z hz (γ z),
      setLIntegral_congr_fun hm fun z _ ↦ hsqa z (dbar γ z)]
    calc ∫⁻ z in (Ω : Set ℂ), ENNReal.ofReal (ddbar ψ z * ‖γ z‖ ^ 2 * Real.exp (ψ z))
        ≤ ∫⁻ z, ENNReal.ofReal (ddbar ψ z * ‖γ z‖ ^ 2 * Real.exp (ψ z)) :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (∫ z, ddbar ψ z * ‖γ z‖ ^ 2 * Real.exp (ψ z)) :=
          (ofReal_integral_eq_lintegral_ofReal hi₁ (.of_forall hnn)).symm
      _ ≤ ENNReal.ofReal (∫ z, ‖dbar γ z‖ ^ 2 * Real.exp (ψ z)) :=
          ENNReal.ofReal_le_ofReal (integral_ddbar_mul_norm_sq_mul_exp_le hΩ hψ hγ hc hs)
      _ = ∫⁻ z, ENNReal.ofReal (‖dbar γ z‖ ^ 2 * Real.exp (ψ z)) :=
          ofReal_integral_eq_lintegral_ofReal hi₂ (.of_forall fun z ↦ by positivity)
      _ = ∫⁻ z in (Ω : Set ℂ), ENNReal.ofReal (‖dbar γ z‖ ^ 2 * Real.exp (ψ z)) := by
          refine (setLIntegral_eq_of_support_subset fun z hz ↦ by_contra fun hzΩ ↦ hz ?_).symm
          simp [dbar_eq_zero_of_notMem_tsupport fun h ↦ hzΩ (hs h)]
  -- the data, divided by the weight `b`
  set F : ℂ → ℂ := fun z ↦ (b z)⁻¹ * f z
  set I : ℂ → ℝ≥0∞ := fun z ↦ ‖f z‖ₑ ^ 2 / ENNReal.ofReal (Laplacian.laplacian φ z) *
    ENNReal.ofReal (Real.exp (-2 * φ z))
  have hFm : AEStronglyMeasurable F (volume.restrict Ω) :=
    (hb.aestronglyMeasurable hm).aemeasurable.inv.aestronglyMeasurable.mul hf
  have hFle : ∀ z ∈ (Ω : Set ℂ), ‖F z‖ₑ ^ 2 ≤ 2 * I z := by
    intro z hz
    rcases (hΔ z hz).eq_or_lt with h0 | h0
    · have : b z = 0 := by simp [b, ← h0]
      simp [F, this]
    have hb0 : 0 < √(Laplacian.laplacian φ z / 2) * Real.exp (φ z) := by
      have := Real.sqrt_pos.2 (half_pos h0)
      positivity
    have e : ‖F z‖ ^ 2 = 2 * (‖f z‖ ^ 2 / Laplacian.laplacian φ z * Real.exp (-2 * φ z)) := by
      have e2 : Real.exp (-2 * φ z) = (Real.exp (φ z) ^ 2)⁻¹ := by
        rw [neg_mul, Real.exp_neg]
        exact congrArg _ (hexp z)
      simp only [F, b, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hb0.le]
      rw [e2, mul_pow, inv_pow, mul_pow, Real.sq_sqrt (half_pos h0).le]
      field_simp
    refine le_of_eq ?_
    simp only [I]
    rw [← ofReal_norm (F z), ← ofReal_norm (f z), ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), e, ENNReal.ofReal_mul two_pos.le,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos h0, ENNReal.ofReal_ofNat]
  have hF2 : ∫⁻ z in (Ω : Set ℂ), ‖F z‖ₑ ^ 2 ≤ 2 * ∫⁻ z in (Ω : Set ℂ), I z := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    exact setLIntegral_mono' hm hFle
  have hF : MemLp F 2 (volume.restrict Ω) := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
    have h := hF2.trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hI)
    rw [← TauCeti.eLpNorm_two_sq_eq_lintegral hFm] at h
    exact (ENNReal.pow_lt_top_iff.1 h).resolve_right two_ne_zero
  -- where the weight vanishes, so does `f`
  have hbF : ∀ᵐ z ∂volume.restrict (Ω : Set ℂ), b z * F z = f z := by
    have hIm : AEMeasurable I (volume.restrict Ω) :=
      ((hf.eNorm.pow_const 2).div (hΔc.aestronglyMeasurable hm).aemeasurable.ennreal_ofReal).mul
        ((Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul hφc)).aestronglyMeasurable hm).aemeasurable.ennreal_ofReal
    filter_upwards [ae_lt_top' hIm hI.ne, ae_restrict_mem hm] with z hz hzΩ
    rcases (hΔ z hzΩ).eq_or_lt with h0 | h0
    · have : f z = 0 := by
        by_contra hfz
        have h1 : ‖f z‖ₑ ^ 2 ≠ 0 := pow_ne_zero _ (eNorm_ne_zero.2 hfz)
        have h2 : ENNReal.ofReal (Real.exp (-2 * φ z)) ≠ 0 :=
          (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
        simp only [I, ← h0, ENNReal.ofReal_zero, ENNReal.div_zero h1, ENNReal.top_mul h2,
          lt_self_iff_false] at hz
      simp [F, this]
    have hb0 : b z ≠ 0 := by
      have := Real.sqrt_pos.2 (half_pos h0)
      exact ofReal_ne_zero.2 (by positivity)
    exact mul_inv_cancel_left₀ hb0 _
  obtain ⟨u, hu, huF, hsol⟩ := exists_solution_of_norm_le ha hb hab hF
  have hloc {c v : ℂ → ℂ} (hc : ContinuousOn c Ω) (hv : MemLp v 2 (volume.restrict Ω)) :
      LocallyIntegrableOn (fun z ↦ c z * v z) Ω :=
    (hv.locallyIntegrableOn one_le_two).continuousOn_mul hc Ω.isOpen.isLocallyClosed
  refine ⟨fun z ↦ a z * u z, ⟨hloc ha hu, (hloc hb hF).congr hbF, fun α hα hc hs ↦ ?_⟩, ?_⟩
  · have hα0 {z : ℂ} (hz : z ∉ (Ω : Set ℂ)) : z ∉ tsupport α := fun h ↦ hz (hs h)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set ℂ)) fun z hz ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun h ↦ hα0 hz (tsupport_dbar_subset α h)],
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set ℂ))
        (f := fun z ↦ f z * α z) fun z hz ↦ by
          simp [image_eq_zero_of_notMem_tsupport (hα0 hz)]]
    refine (hsol ⟨α, hα, hc, hs⟩).trans (congr_arg Neg.neg (integral_congr_ae ?_))
    filter_upwards [hbF] with z hz
    change b z * F z * α z = f z * α z
    rw [hz]
  · have hU : ∫⁻ z in (Ω : Set ℂ), ‖a z * u z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-2 * φ z)) =
        ∫⁻ z in (Ω : Set ℂ), ‖u z‖ₑ ^ 2 := by
      refine setLIntegral_congr_fun hm fun z _ ↦ ?_
      have e : Real.exp (ψ z) * Real.exp (-2 * φ z) = 1 := by
        rw [← Real.exp_add]
        exact Real.exp_eq_one_iff _ |>.2 (by simp only [ψ]; ring)
      rw [hsqa, ← ENNReal.ofReal_mul (by positivity), mul_assoc, e, mul_one,
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [hU]
    refine le_trans ?_ hF2
    rw [← TauCeti.eLpNorm_two_sq_eq_lintegral hu.aestronglyMeasurable,
      ← TauCeti.eLpNorm_two_sq_eq_lintegral hFm]
    exact pow_le_pow_left huF 2

end FockHankel
