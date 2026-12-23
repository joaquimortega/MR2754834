/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHankel.Compactness
public import FockHankel.Schatten
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic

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

variable {φ : ℂ → ℝ} {μ : Measure ℂ} {g : ℂ → ℂ} {K : ℂ → ℂ → ℂ}

/-- The squared `L²(e^{-2φ})` norm as a lower integral. -/
private theorem lintegral_enorm_sq_eq (u : Lp ℂ 2 (fockMeasure φ)) :
    ∫⁻ z, ‖u z‖ₑ ^ 2 ∂fockMeasure φ = ENNReal.ofReal (‖u‖ ^ 2) := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := fockMeasure φ) (f := u) (p := 2)
    two_ne_zero (Lp.aestronglyMeasurable u)
  rw [ENNReal.ofReal_pow (norm_nonneg _), Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u)]
  simpa using h.symm

/-- The squared norm of an element of `F²_φ`, in terms of its entire representative. -/
private theorem lintegral_entire_sq_eq (hφ : IsDoublingWeight φ μ) {f : fockSpace φ}
    {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    (hf : (f : Lp ℂ 2 (fockMeasure φ)) =ᵐ[fockMeasure φ] h) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (-2 * φ z)) * ‖h z‖ₑ ^ 2 = ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [show ‖f‖ = ‖(f : Lp ℂ 2 (fockMeasure φ))‖ from rfl, ← lintegral_enorm_sq_eq,
    lintegral_congr_ae (g := fun z ↦ ‖h z‖ₑ ^ 2) (hf.mono fun z hz ↦ by simp only [hz]),
    fockMeasure, lintegral_withDensity_eq_lintegral_mul]
  · rfl
  · exact (Real.continuous_exp.comp (hφ.continuous.const_mul _)).measurable.ennreal_ofReal
  · exact hh.continuous.measurable.eNorm.pow_const 2

/-- The diagonal of the Bergman kernel: `K(w, w) ≃ e^{2φ(w)} / ρ(w)²`. -/
private theorem kernel_diag (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ K, IsBergmanKernel φ K → ∀ w,
        0 < ‖K w w‖ ∧ Real.exp (-2 * φ w) * ‖K w w‖ ≤ C / massRadius μ w ^ 2 ∧
          1 / massRadius μ w ^ 2 ≤ C * (Real.exp (-2 * φ w) * ‖K w w‖) := by
  obtain ⟨α, C, hα, hC, H⟩ := lemma6 Cd
  refine ⟨C, hC, fun φ μ hφ hd K hK w ↦ ?_⟩
  have hρ : 0 < massRadius μ w := (hφ.isDoublingMeasure hd).massRadius_pos w
  obtain ⟨-, -, h1, h2⟩ := H φ μ hφ hd K hK w w (by rw [dist_self]; positivity)
  have he : Real.exp (-2 * φ w) * Real.exp (φ w + φ w) = 1 := by
    rw [← Real.exp_add, ← Real.exp_zero]; ring_nf
  have key : Real.exp (-2 * φ w) * (Real.exp (φ w + φ w) / (massRadius μ w * massRadius μ w))
      = 1 / massRadius μ w ^ 2 := by
    rw [← mul_div_assoc, he, sq]
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-2 * φ w)).le
  have h4 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-2 * φ w)).le
  rw [mul_left_comm, key] at h3 h4
  rw [mul_one_div] at h4
  refine ⟨lt_of_lt_of_le (by positivity) h1, h4, ?_⟩
  have h5 := mul_le_mul_of_nonneg_left h3 hC.le
  rwa [mul_inv_cancel_left₀ hC.ne'] at h5

/-- An element of `F²_φ` with the values of `k_w` is `kernelVec`. -/
private theorem eq_kernelVec (hφ : IsDoublingWeight φ μ) (hK : IsBergmanKernel φ K) (w : ℂ)
    {k : fockSpace φ} (hk : (k : Lp ℂ 2 (fockMeasure φ)) =ᵐ[fockMeasure φ] normKernel K w) :
    k = kernelVec hφ hK w :=
  Subtype.ext <| Lp.ext <| hk.trans (coeFn_kernelVec hφ hK w).symm

/-- `|⟨b, k_w⟩|² = |b(w)|² / K(w, w)`. -/
private theorem enorm_inner_kernelVec_sq (hφ : IsDoublingWeight φ μ) (hK : IsBergmanKernel φ K)
    (w : ℂ) {f : fockSpace φ} {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    (hf : (f : Lp ℂ 2 (fockMeasure φ)) =ᵐ[fockMeasure φ] h) :
    ‖⟪f, kernelVec hφ hK w⟫_ℂ‖ₑ ^ 2 = ENNReal.ofReal (‖h w‖ ^ 2 / ‖K w w‖) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_inner_symm,
    inner_kernelVec hφ hK w hh hf, norm_div, norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (norm_nonneg _)]

/-- An orthonormal family of `F²_φ` is countable. -/
private theorem countable_of_orthonormal {ι : Type*} {v : ι → fockSpace φ}
    (hv : Orthonormal ℂ v) : Countable ι := by
  have : SFinite (fockMeasure φ) := by unfold fockMeasure; infer_instance
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  exact hv.countable_of_separableSpace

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
  obtain ⟨C, hC, hdiag⟩ := kernel_diag Cd
  refine ⟨C, hC, fun φ μ hφ hd K hK k hk H _ _ _ T p hp ↦ ?_⟩
  have := completeSpace_fockSpace hφ
  have hp0 : 0 < p := by linarith
  rcases eq_top_or_lt_top (∑' n, (T.singularValue n : ℝ≥0∞) ^ p) with htop | hlt
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hC).ne']
    exact le_top
  have hT : IsCompactOperator T :=
    ((memSchatten_iff_tsum_lt_top hp0).2 hlt).isCompactOperator hp0
  obtain ⟨ι, b, s, hbs⟩ := exists_isSingularBasis hT
  have : Countable ι := countable_of_orthonormal b.orthonormal
  choose h hh hbh using fun i ↦ (b i).property
  have hpt : ∀ w, ENNReal.ofReal (‖T (k w)‖ ^ p / massRadius μ w ^ 2) ≤
      ∑' i, ENNReal.ofReal (s i) ^ p *
        (ENNReal.ofReal C * (ENNReal.ofReal (Real.exp (-2 * φ w)) * ‖h i w‖ₑ ^ 2)) := by
    intro w
    obtain ⟨hpos, -, hlow⟩ := hdiag φ μ hφ hd K hK w
    have hk1 : ‖k w‖ ≤ 1 := by rw [eq_kernelVec hφ hK w (hk w), norm_kernelVec]
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity)]
    refine (mul_le_mul_left (ofReal_norm_apply_rpow_le hbs hp hk1) _).trans ?_
    rw [← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun i ↦ ?_
    rw [mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [eq_kernelVec hφ hK w (hk w), enorm_inner_kernelVec_sq hφ hK w (hh i) (hbh i),
      ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hC.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos, ← one_div]
    have := mul_le_mul_of_nonneg_left hlow (sq_nonneg ‖h i w‖)
    linarith
  refine (lintegral_mono hpt).trans ?_
  have hmeas : ∀ i, Measurable fun w ↦
      ENNReal.ofReal (Real.exp (-2 * φ w)) * ‖h i w‖ₑ ^ 2 := fun i ↦
    (Real.continuous_exp.comp (hφ.continuous.const_mul _)).measurable.ennreal_ofReal.mul
      ((hh i).continuous.measurable.eNorm.pow_const 2)
  rw [lintegral_tsum fun i ↦ (((hmeas i).const_mul _).const_mul _).aemeasurable,
    tsum_singularValue_rpow_eq hbs hp0, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i ↦ le_of_eq ?_
  rw [lintegral_const_mul _ ((hmeas i).const_mul _), lintegral_const_mul _ (hmeas i),
    lintegral_entire_sq_eq hφ (hh i) (hbh i), b.orthonormal.norm_eq_one i,
    one_pow, ENNReal.ofReal_one, mul_one, mul_comm]

/-- The subharmonicity argument in the proof of Theorem 5: if `g' ρ ∈ L^p(ρ⁻² dm)`, then
`|g'| ρ → 0` at infinity. -/
theorem tendsto_of_lintegral_lt_top (hφ : IsDoublingWeight φ μ) (hg : Differentiable ℂ g) {p : ℝ}
    (hp : 0 < p) (hI : ∫⁻ z, ENNReal.ofReal
      ((‖deriv g z‖ * massRadius μ z) ^ p / massRadius μ z ^ 2) < ∞) :
    Tendsto (fun z ↦ ‖deriv g z‖ * massRadius μ z) (cocompact ℂ) (𝓝 0) := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  have hμ := hφ.isDoublingMeasure hd
  have hρ : ∀ w, 0 < massRadius μ w := hμ.massRadius_pos
  obtain ⟨c, hc, H⟩ := lemma2 Cd (1 / 2)
  have hg' : Differentiable ℂ (deriv g) :=
    fun z ↦ (hg.differentiableOn.deriv isOpen_univ).differentiableAt univ_mem
  set F : ℂ → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal ((‖deriv g z‖ * massRadius μ z) ^ p / massRadius μ z ^ 2) with hF
  set c' : ℝ := max c c⁻¹ ^ |p - 2|
  have hc' : 0 < c' := Real.rpow_pos_of_pos (lt_max_of_lt_left hc) _
  have key : ∀ z, ENNReal.ofReal ((‖deriv g z‖ * massRadius μ z) ^ p) ≤
      ENNReal.ofReal (4 / Real.pi * c') *
        ∫⁻ ζ in ball z (1 / 2 * massRadius μ z), F ζ := by
    intro z
    have hr : 0 < 1 / 2 * massRadius μ z := by have := hρ z; positivity
    have hsub := ofReal_pi_mul_sq_mul_norm_rpow_le_setLIntegral_ball (a := z) hr
      hg'.differentiableOn hp.le
    have hpt : ∀ ζ ∈ ball z (1 / 2 * massRadius μ z),
        ENNReal.ofReal (massRadius μ z ^ (p - 2)) * ENNReal.ofReal (‖deriv g ζ‖ ^ p) ≤
          ENNReal.ofReal c' * F ζ := by
      intro ζ hζ
      obtain ⟨h1, h2⟩ := H μ hμ z ζ hζ
      have hζ0 := hρ ζ
      have hρpow : massRadius μ z ^ (p - 2) ≤ c' * massRadius μ ζ ^ (p - 2) := by
        have hM : (0 : ℝ) < max c c⁻¹ := lt_max_of_lt_left hc
        rcases le_total 0 (p - 2) with hq | hq
        · simp only [c', abs_of_nonneg hq]
          rw [← Real.mul_rpow hM.le hζ0.le]
          exact Real.rpow_le_rpow (hρ z).le
            (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hζ0.le)) hq
        · simp only [c', abs_of_nonpos hq]
          rw [Real.rpow_neg hM.le, ← Real.inv_rpow hM.le,
            ← Real.mul_rpow (inv_nonneg.2 hM.le) hζ0.le]
          refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ hq
          refine le_trans (mul_le_mul_of_nonneg_right ?_ hζ0.le) h1
          exact inv_anti₀ hc (le_max_left _ _)
      simp only [hF]
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (hρ z).le _), ← ENNReal.ofReal_mul hc'.le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.mul_rpow (norm_nonneg _) hζ0.le, mul_div_assoc,
        ← Real.rpow_natCast (massRadius μ ζ) 2, ← Real.rpow_sub hζ0, Nat.cast_ofNat,
        mul_left_comm]
      rw [mul_comm (‖deriv g ζ‖ ^ p)]
      exact mul_le_mul_of_nonneg_right hρpow (Real.rpow_nonneg (norm_nonneg (deriv g ζ)) p)
    have hid : (‖deriv g z‖ * massRadius μ z) ^ p = 4 / Real.pi *
        (massRadius μ z ^ (p - 2) *
          (Real.pi * (1 / 2 * massRadius μ z) ^ 2 * ‖deriv g z‖ ^ p)) := by
      have h2 : massRadius μ z ^ (p - 2) * massRadius μ z ^ 2 = massRadius μ z ^ p := by
        rw [← Real.rpow_natCast (massRadius μ z) 2, ← Real.rpow_add (hρ z), Nat.cast_ofNat,
          sub_add_cancel]
      rw [Real.mul_rpow (norm_nonneg _) (hρ z).le, ← h2]
      field_simp
      ring
    rw [hid, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (p := 4 / Real.pi)
      (by positivity), mul_assoc (ENNReal.ofReal (4 / Real.pi))]
    refine mul_le_mul_right ?_ _
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hρ z).le _)]
    refine (mul_le_mul_right hsub _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' measurableSet_ball hpt
  -- the tail of the integral
  have htail : Tendsto (fun n : ℕ ↦ ∫⁻ ζ in (ball (0 : ℂ) n)ᶜ, F ζ) atTop (𝓝 0) := by
    have hfin : IsFiniteMeasure (volume.withDensity F) := isFiniteMeasure_withDensity hI.ne
    have h := tendsto_measure_iInter_atTop (μ := volume.withDensity F)
      (s := fun n : ℕ ↦ (ball (0 : ℂ) n)ᶜ)
      (fun n ↦ measurableSet_ball.compl.nullMeasurableSet)
      (fun m n hmn ↦ compl_subset_compl.2 (ball_subset_ball (Nat.cast_le.2 hmn)))
      ⟨0, measure_ne_top _ _⟩
    have h0 : ⋂ n : ℕ, (ball (0 : ℂ) n)ᶜ = ∅ := by
      rw [← compl_iUnion, iUnion_ball_nat, compl_univ]
    rw [h0, measure_empty] at h
    exact h.congr fun n ↦ withDensity_apply _ measurableSet_ball.compl
  have hn : Tendsto (fun z : ℂ ↦ ⌊(‖z‖ - massRadius μ 0) / 2⌋₊) (cocompact ℂ) atTop := by
    refine tendsto_nat_floor_atTop.comp (Tendsto.atTop_div_const two_pos ?_)
    exact tendsto_atTop_add_const_right _ _ tendsto_norm_cocompact_atTop
  have hpow : Tendsto (fun z ↦ ENNReal.ofReal ((‖deriv g z‖ * massRadius μ z) ^ p))
      (cocompact ℂ) (𝓝 0) := by
    have hbound := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (4 / Real.pi * c'))
      (htail.comp hn) (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hbound
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (massRadius μ 0)] with z hz
    refine (key z).trans (mul_le_mul_right (lintegral_mono_set fun ζ hζ ↦ ?_) _)
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
    refine (Nat.floor_le (by linarith)).trans ?_
    have h1 : massRadius μ z ≤ massRadius μ 0 + ‖z‖ := by
      simpa using massRadius_le_add_dist μ z 0
    have h2 : ‖z‖ - ‖ζ‖ ≤ ‖ζ - z‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    rw [mem_ball, dist_eq_norm] at hζ
    linarith
  have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hpow
  have h2 := h1.rpow_const (p := p⁻¹) (Or.inr (inv_nonneg.2 hp.le))
  rw [ENNReal.toReal_zero, Real.zero_rpow (inv_ne_zero hp.ne')] at h2
  refine h2.congr fun z ↦ ?_
  have h0 : 0 ≤ ‖deriv g z‖ * massRadius μ z := mul_nonneg (norm_nonneg _) (hρ z).le
  rw [Function.comp_apply, ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _),
    Real.rpow_rpow_inv h0 hp.ne']

/-- The Toeplitz operator of the proof of Theorem 5: `⟨M* M f, h⟩ = ∫ f h̄ |m|² e^{-2φ} dm` for the
multiplication `M f = m f`. -/
theorem inner_adjoint_comp_self_eq (hφ : IsDoublingWeight φ μ) {m : ℂ → ℂ}
    {M : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ)} (hM : IsMulOperator φ m M) (f h : fockSpace φ) :
    haveI := completeSpace_fockSpace hφ
    ⟪h, (M.adjoint ∘L M) f⟫_ℂ =
      ∫ z, (f : Lp ℂ 2 (fockMeasure φ)) z * conj ((h : Lp ℂ 2 (fockMeasure φ)) z) *
        ((‖m z‖ ^ 2 : ℝ) : ℂ) ∂fockMeasure φ := by
  have := completeSpace_fockSpace hφ
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hM f, hM h] with z hf hh
  rw [hf, hh, RCLike.inner_apply, map_mul, ofReal_pow, ← Complex.mul_conj']
  ring

/-- The sufficiency part for the multiplication operator: if `∫ |m|^p ρ⁻² dm < ∞`, `p ≥ 2`, and the
operator `M f = m f` is compact, then `M ∈ S^p`. As in the paper, the proof shows that the Toeplitz
operator `M* M` is in `S^{p/2}`. -/
theorem memSchatten_mulOperator (hφ : IsDoublingWeight φ μ) {m : ℂ → ℂ} (hm : Measurable m)
    {M : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ)} (hM : IsMulOperator φ m M)
    (hc : IsCompactOperator M) {p : ℝ} (hp : 2 ≤ p)
    (hI : ∫⁻ z, ENNReal.ofReal (‖m z‖ ^ p / massRadius μ z ^ 2) < ∞) : MemSchatten p M := by
  have := completeSpace_fockSpace hφ
  have hp0 : 0 < p := by linarith
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨C, hC, hdiag⟩ := kernel_diag Cd
  obtain ⟨K, hK, -⟩ := existsUnique_isBergmanKernel hφ.continuous
  obtain ⟨ι, b, s, hbs⟩ := exists_isSingularBasis hc
  set T := M.adjoint ∘L M with hT
  -- `b` is a basis of singular vectors of the Toeplitz operator `T = M* M`
  have hself : T.adjoint = T := by
    rw [hT, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have hbsT : IsSingularBasis T b fun i ↦ s i ^ 2 := by
    refine ⟨fun i ↦ sq_nonneg _, fun i ↦ ?_⟩
    rw [hself, ContinuousLinearMap.comp_apply, hbs.apply_eq, map_smul, hbs.apply_eq, smul_smul,
      ← ofReal_mul, ← sq]
  rw [← memSchatten_adjoint_comp_self_iff hp0, ← hT,
    memSchatten_iff_tsum_lt_top (by positivity), tsum_singularValue_rpow_eq hbsT (by positivity)]
  choose h hh hbh using fun i ↦ (b i).property
  have hmeas : ∀ i, Measurable fun z ↦ ‖h i z‖ₑ ^ 2 := fun i ↦
    (hh i).continuous.measurable.eNorm.pow_const 2
  set G : ℂ → ℝ≥0∞ := fun z ↦ ‖m z‖ₑ with hG
  have hGm : Measurable G := hm.eNorm
  -- Jensen's inequality for the probability measure `|b i|² dν`
  have hJ : ∀ i, ENNReal.ofReal (s i ^ 2) ^ (p / 2) ≤
      ∫⁻ z, G z ^ p * ‖h i z‖ₑ ^ 2 ∂fockMeasure φ := by
    intro i
    set P := (fockMeasure φ).withDensity fun z ↦ ‖h i z‖ₑ ^ 2 with hP
    have hPint : ∀ F : ℂ → ℝ≥0∞, Measurable F →
        ∫⁻ z, F z ∂P = ∫⁻ z, F z * ‖h i z‖ₑ ^ 2 ∂fockMeasure φ := by
      intro F hF
      rw [hP, lintegral_withDensity_eq_lintegral_mul _ (hmeas i) hF]
      simp only [Pi.mul_apply, mul_comm]
    have : IsProbabilityMeasure P := by
      refine ⟨?_⟩
      rw [← lintegral_one, hPint _ measurable_const]
      simp only [one_mul]
      rw [lintegral_congr_ae (g := fun z ↦ ‖(b i : Lp ℂ 2 (fockMeasure φ)) z‖ₑ ^ 2)
          ((hbh i).mono fun z hz ↦ by simp only [hz]),
        lintegral_enorm_sq_eq, show ‖(b i : Lp ℂ 2 (fockMeasure φ))‖ = 1 from
          b.orthonormal.norm_eq_one i, one_pow, ENNReal.ofReal_one]
    have hsq : ENNReal.ofReal (s i ^ 2) = ∫⁻ z, G z ^ (2 : ℝ) ∂P := by
      have hMb : ‖M (b i)‖ ^ 2 = s i ^ 2 := by
        have h1 := ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right M (b i)
        rw [← hT, hbs.apply_eq, inner_smul_right, inner_self_eq_norm_sq_to_K,
          b.orthonormal.norm_eq_one i] at h1
        simpa [← ofReal_pow] using h1
      rw [← hMb, ← lintegral_enorm_sq_eq, hPint _ (hGm.pow_const _)]
      refine lintegral_congr_ae ?_
      filter_upwards [hM (b i), hbh i] with z h1 h2
      rw [h1, h2, eNorm_mul, mul_pow, ENNReal.rpow_two]
    have hle := eLpNorm'_le_eLpNorm'_of_exponent_le (μ := P) (f := G) two_pos hp
      hGm.aestronglyMeasurable
    simp only [eLpNorm'_eq_lintegral_eNorm, eNorm_eq_self] at hle
    have hle' := ENNReal.rpow_le_rpow hle hp0.le
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
      one_div_mul_eq_div, ← hsq, hPint _ (hGm.pow_const _)] at hle'
    exact hle'
  -- Bessel's inequality: `∑ |b i z|² ≤ K(z, z)`
  have hB : ∀ (t : Finset ι) z, ∑ i ∈ t, ‖h i z‖ₑ ^ 2 ≤ ENNReal.ofReal ‖K z z‖ := by
    intro t z
    obtain ⟨hpos, -, -⟩ := hdiag φ μ hφ hd K hK z
    have h1 := b.orthonormal.sum_inner_products_le (kernelVec hφ hK z) (s := t)
    rw [norm_kernelVec, one_pow] at h1
    have h2 : ∀ i, ‖⟪b i, kernelVec hφ hK z⟫_ℂ‖ ^ 2 = ‖h i z‖ ^ 2 / ‖K z z‖ := fun i ↦ by
      rw [norm_inner_symm, inner_kernelVec hφ hK z (hh i) (hbh i), norm_div, norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (norm_nonneg _)]
    simp only [h2, ← Finset.sum_div] at h1
    rw [div_le_one hpos] at h1
    refine le_of_eq_of_le ?_ (ENNReal.ofReal_le_ofReal h1)
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg _]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  refine lt_of_le_of_lt (b := ENNReal.ofReal C *
      ∫⁻ z, ENNReal.ofReal (‖m z‖ ^ p / massRadius μ z ^ 2)) ?_
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI)
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun t ↦ (Finset.sum_le_sum fun i _ ↦ hJ i).trans ?_
  rw [← lintegral_finsetSum t fun i _ ↦ (hGm.pow_const p).fun_mul (hmeas i),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, fockMeasure,
    lintegral_withDensity_eq_lintegral_mul]
  · refine lintegral_mono fun z ↦ ?_
    obtain ⟨-, hup, -⟩ := hdiag φ μ hφ hd K hK z
    rw [Pi.mul_apply, ← Finset.mul_sum, mul_left_comm]
    refine (mul_le_mul_right (mul_le_mul_right (hB t z) _) _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, hG]
    simp only
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC.le]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (mul_le_mul_of_nonneg_left hup (by positivity)).trans_eq ?_
    ring
  · exact (Real.continuous_exp.comp (hφ.continuous.const_mul _)).measurable.ennreal_ofReal
  · exact Finset.measurable_sum t fun i _ ↦ (hGm.pow_const p).fun_mul (hmeas i)

/-- The necessity part of **Theorem 5**, for `p ≥ 2`. -/
theorem lintegral_lt_top_of_memSchatten (hφ : IsDoublingWeight φ μ) (hg : Differentiable ℂ g)
    {T : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ)} (hT : IsHankelOperator φ g T) {p : ℝ}
    (hp : 2 ≤ p) (hS : MemSchatten p T) :
    ∫⁻ z, ENNReal.ofReal ((‖deriv g z‖ * massRadius μ z) ^ p / massRadius μ z ^ 2) < ∞ := by
  have := completeSpace_fockSpace hφ
  have hp0 : 0 < p := by linarith
  obtain ⟨Cd, hd⟩ := hφ.doubling
  have hρ : ∀ w, 0 < massRadius μ w := (hφ.isDoublingMeasure hd).massRadius_pos
  obtain ⟨α₀, hα₀, H⟩ := le_setLIntegral_hankel_kernel Cd
  obtain ⟨c, hc, Hc⟩ := H α₀ hα₀ le_rfl
  obtain ⟨C, -, H8⟩ := lintegral_norm_normKernel_rpow_le Cd
  obtain ⟨K, hK, -⟩ := existsUnique_isBergmanKernel hφ.continuous
  have h8 := H8 φ μ hφ hd K hK (kernelVec hφ hK) (coeFn_kernelVec hφ hK) _ T p hp
  have hfin : ∫⁻ w, ENNReal.ofReal (‖T (kernelVec hφ hK w)‖ ^ p / massRadius μ w ^ 2) < ∞ :=
    h8.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((memSchatten_iff_tsum_lt_top hp0).1 hS))
  have hpt : ∀ w, c * (‖deriv g w‖ * massRadius μ w) ^ 2 ≤ ‖T (kernelVec hφ hK w)‖ ^ 2 := by
    intro w
    refine (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 ?_
    refine (Hc φ μ hφ hd K hK g hg w).trans ?_
    rw [← lintegral_enorm_sq_eq]
    refine (setLIntegral_le_lintegral _ _).trans_eq (lintegral_congr_ae ?_)
    filter_upwards [hT.apply_normKernel hφ hK hg w (coeFn_kernelVec hφ hK w)] with z hz
    rw [hz]
  set A : ℝ := (c ^ (p / 2))⁻¹ with hA
  have hA0 : 0 ≤ A := inv_nonneg.2 (Real.rpow_nonneg hc.le _)
  refine lt_of_le_of_lt (b := ENNReal.ofReal A *
      ∫⁻ w, ENNReal.ofReal (‖T (kernelVec hφ hK w)‖ ^ p / massRadius μ w ^ 2)) ?_
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun w ↦ ?_
  rw [← ENNReal.ofReal_mul hA0, ← mul_div_assoc]
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
  have h0 : 0 ≤ ‖deriv g w‖ * massRadius μ w := mul_nonneg (norm_nonneg _) (hρ w).le
  have hsq : ∀ x : ℝ, 0 ≤ x → (x ^ 2) ^ (p / 2) = x ^ p := fun x hx ↦ by
    rw [← Real.rpow_natCast_mul hx]
    congr 1
    push_cast
    ring
  have h1 := Real.rpow_le_rpow (mul_nonneg hc.le (sq_nonneg _)) (hpt w) (by positivity : 0 ≤ p / 2)
  rw [Real.mul_rpow hc.le (sq_nonneg _), hsq _ h0, hsq _ (norm_nonneg _)] at h1
  rw [hA, inv_mul_eq_div, le_div_iff₀' (Real.rpow_pos_of_pos hc _)]
  exact h1

/-- **Theorem 5**: for `p > 2` the Hankel operator with symbol `ḡ` is in `S^p` if and only if
`g' ρ ∈ L^p(ρ⁻² dm)`. -/
theorem theorem5 (hφ : IsDoublingWeight φ μ) (hg : Differentiable ℂ g) {p : ℝ} (hp : 2 < p) :
    (∃ T : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ), IsHankelOperator φ g T ∧ MemSchatten p T) ↔
      ∫⁻ z, ENNReal.ofReal ((‖deriv g z‖ * massRadius μ z) ^ p / massRadius μ z ^ 2) < ∞ := by
  have := completeSpace_fockSpace hφ
  refine ⟨fun ⟨T, hT, hS⟩ ↦ lintegral_lt_top_of_memSchatten hφ hg hT hp.le hS, fun hI ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  obtain ⟨Cd, hd⟩ := hφ.doubling
  have hρ : ∀ w, 0 < massRadius μ w := (hφ.isDoublingMeasure hd).massRadius_pos
  have h0 := tendsto_of_lintegral_lt_top hφ hg hp0 hI
  have hg' : Differentiable ℂ (deriv g) :=
    fun z ↦ (hg.differentiableOn.deriv isOpen_univ).differentiableAt univ_mem
  set m : ℂ → ℂ := fun z ↦ deriv g z * (massRadius μ z : ℂ) with hm
  have hmc : Continuous m :=
    hg'.continuous.mul (continuous_ofReal.comp (continuous_massRadius μ))
  have hmn : ∀ z, ‖m z‖ = ‖deriv g z‖ * massRadius μ z := fun z ↦ by
    rw [hm]
    simp only [norm_mul, norm_real, Real.norm_of_nonneg (hρ z).le]
  have hm0 : Tendsto m (cocompact ℂ) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (h0.congr fun z ↦ (hmn z).symm)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ z, ‖m z‖ ≤ B := by
    let f : ZeroAtInftyContinuousMap ℂ ℂ := ⟨⟨m, hmc⟩, hm0⟩
    exact ⟨‖f.toBCF‖, f.toBCF.norm_coe_le_norm⟩
  obtain ⟨T, hT⟩ := (theorem3 hφ hg).2 ⟨B, fun z ↦ (hmn z).symm.trans_le (hB z)⟩
  obtain ⟨M, hM, -⟩ := exists_isMulOperator φ hmc.measurable hB
  have hMS : MemSchatten p M := by
    refine memSchatten_mulOperator hφ hmc.measurable hM
      (isCompactOperator_of_tendsto_zero hφ hmc hm0 hM) hp.le ?_
    simpa only [hmn] using hI
  obtain ⟨C, hC, H⟩ := norm_hankel_apply_le Cd
  refine ⟨T, hT, hMS.of_norm_apply_le hp0 (C := C) fun f ↦ ?_⟩
  have h1 := H φ μ hφ hd g hg T hT f
  rw [← eLpNorm_congr_ae (hM f)] at h1
  have h2 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top (M f))) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le, ← Lp.norm_def, ← Lp.norm_def] at h2

/-- **Theorem 5**, second part: a Hankel operator that is Hilbert–Schmidt, or in `S^p` with
`0 < p ≤ 2`, has a constant symbol. -/
theorem theorem5_hilbertSchmidt (hφ : IsDoublingWeight φ μ) (hg : Differentiable ℂ g)
    {T : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ)} (hT : IsHankelOperator φ g T) {p : ℝ}
    (hp : 0 < p) (hp2 : p ≤ 2) (hS : MemSchatten p T) : ∃ a, ∀ z, g z = a := by
  have := completeSpace_fockSpace hφ
  obtain ⟨Cd, hd⟩ := hφ.doubling
  have hρ : ∀ w, 0 < massRadius μ w := (hφ.isDoublingMeasure hd).massRadius_pos
  have hI := lintegral_lt_top_of_memSchatten hφ hg hT le_rfl (hS.mono hp hp2)
  have hg' : Differentiable ℂ (deriv g) :=
    fun z ↦ (hg.differentiableOn.deriv isOpen_univ).differentiableAt univ_mem
  have heq : ∀ z, ENNReal.ofReal ((‖deriv g z‖ * massRadius μ z) ^ (2 : ℝ) / massRadius μ z ^ 2) =
      ENNReal.ofReal (‖deriv g z‖ ^ (2 : ℝ)) := fun z ↦ by
    rw [Real.rpow_two, Real.rpow_two, mul_pow, mul_div_assoc, div_self (pow_ne_zero 2 (hρ z).ne'),
      mul_one]
  simp only [heq] at hI
  have h0 : ∀ z, deriv g z = 0 := by
    intro z
    by_contra hz
    have hpos : 0 < Real.pi * ‖deriv g z‖ ^ (2 : ℝ) :=
      mul_pos Real.pi_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 hz) _)
    set I := ∫⁻ z, ENNReal.ofReal (‖deriv g z‖ ^ (2 : ℝ))
    set r : ℝ := I.toReal / (Real.pi * ‖deriv g z‖ ^ (2 : ℝ)) + 1 with hr
    have hr1 : 1 ≤ r := le_add_of_nonneg_left (div_nonneg ENNReal.toReal_nonneg hpos.le)
    have hsub := ofReal_pi_mul_sq_mul_norm_rpow_le_setLIntegral_ball (a := z) (r := r)
      (by linarith) hg'.differentiableOn (zero_le_two (α := ℝ))
    have h1 := ENNReal.toReal_mono hI.ne (hsub.trans (setLIntegral_le_lintegral _ _))
    rw [ENNReal.toReal_ofReal (by positivity), mul_right_comm] at h1
    have h2 : Real.pi * ‖deriv g z‖ ^ (2 : ℝ) * r =
        I.toReal + Real.pi * ‖deriv g z‖ ^ (2 : ℝ) := by
      rw [hr, mul_add, mul_one, mul_div_cancel₀ _ hpos.ne']
    have h3 : Real.pi * ‖deriv g z‖ ^ (2 : ℝ) * r ≤ Real.pi * ‖deriv g z‖ ^ (2 : ℝ) * r ^ 2 :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ hr1 two_ne_zero) hpos.le
    change _ ≤ I.toReal at h1
    linarith
  exact ⟨g 0, fun z ↦ is_const_of_deriv_eq_zero hg h0 z 0⟩

end FockHankel
