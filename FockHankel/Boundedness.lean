/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHankel.Hankel
public import FockHankel.Hormander

/-!
# Boundedness of the Hankel operators (Theorem 3)

Section 3 of O. Constantin and J. Ortega-Cerdà, *Some spectral properties of the canonical solution
operator to `∂̄` on weighted Fock spaces*, J. Math. Anal. Appl. **377** (2011), 353–361: the
estimate (6), the characterization of the bounded Hankel operators (Theorem 3) and the remark after
it.

* The estimate (6) (`exists_isCanonicalSolution`): Hörmander's theorem (Theorem 2, proved in
  `FockHankel.Hormander`) for a smooth regularization of the weight gives a solution of `∂̄u = f`,
  and the canonical solution has a smaller norm.
* Lower bound (`le_setLIntegral_hankel_kernel`): the normalized kernel is large near the diagonal,
  and Cauchy's estimate controls `g'(λ)` by the integral of `|g - g(λ)|²` over a disc.
* Theorem 3: if `|g'| ρ` is bounded then `g` is a polynomial, hence a symbol, and the map which
  takes `f` to the canonical solution of `∂̄u = conj(g') f` is the bounded extension. The converse
  uses the formula (5) and the lower bound. -/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

@[expose] public noncomputable section

namespace FockHankel

variable {φ : ℂ → ℝ} {μ : Measure ℂ} {g : ℂ → ℂ}

/-- The square of the norm of `L²(e^{-2φ})` as an integral against `dm`. -/
private theorem sq_eLpNorm_fockMeasure (hφ : Continuous φ) {h : ℂ → ℂ}
    (hh : AEStronglyMeasurable h volume) :
    eLpNorm h 2 (fockMeasure φ) ^ 2 =
      ∫⁻ z, ‖h z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-2 * φ z)) := by
  rw [TauCeti.eLpNorm_two_sq_eq_lintegral
      (hh.mono_ac (fockMeasure_absolutelyContinuous φ)), fockMeasure,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (by fun_prop) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact lintegral_congr fun z ↦ by rw [Pi.mul_apply, mul_comm]

/-- A sum of canonical solutions is the canonical solution for the sum of the data. -/
private theorem isCanonicalSolution_add (hφ : Continuous φ) {f₁ f₂ u₁ u₂ : ℂ → ℂ}
    (h₁ : IsCanonicalSolution φ f₁ u₁) (h₂ : IsCanonicalSolution φ f₂ u₂) :
    IsCanonicalSolution φ (f₁ + f₂) (u₁ + u₂) := by
  obtain ⟨s₁, m₁, o₁⟩ := (isCanonicalSolution_iff hφ).1 h₁
  obtain ⟨s₂, m₂, o₂⟩ := (isCanonicalSolution_iff hφ).1 h₂
  have n₁ := (memLp_fockMeasure_iff hφ).2 m₁
  have n₂ := (memLp_fockMeasure_iff hφ).2 m₂
  refine (isCanonicalSolution_iff hφ).2
    ⟨?_, (memLp_fockMeasure_iff hφ).1 (n₁.add n₂), fun h hh ↦ ?_⟩
  · exact s₁.add s₂
  · have hh' := ((memFock_two_iff hφ).1 hh).2
    have e₁ := o₁ h hh
    have e₂ := o₂ h hh
    rw [← inner_toLp_fockMeasure hφ hh' n₁] at e₁
    rw [← inner_toLp_fockMeasure hφ hh' n₂] at e₂
    rw [← inner_toLp_fockMeasure hφ hh' (n₁.add n₂), MemLp.toLp_add n₁ n₂, inner_add_right, e₁, e₂,
      add_zero]

/-- A multiple of a canonical solution is the canonical solution for the multiple of the data. -/
private theorem isCanonicalSolution_const_smul (hφ : Continuous φ) (c : ℂ) {f u : ℂ → ℂ}
    (h : IsCanonicalSolution φ f u) : IsCanonicalSolution φ (c • f) (c • u) := by
  obtain ⟨s, m, o⟩ := (isCanonicalSolution_iff hφ).1 h
  have n := (memLp_fockMeasure_iff hφ).2 m
  refine (isCanonicalSolution_iff hφ).2
    ⟨?_, (memLp_fockMeasure_iff hφ).1 (n.const_smul c), fun k hk ↦ ?_⟩
  · exact s.const_mul c
  · have hk' := ((memFock_two_iff hφ).1 hk).2
    have e := o k hk
    rw [← inner_toLp_fockMeasure hφ hk' n] at e
    rw [← inner_toLp_fockMeasure hφ hk' (n.const_smul c), MemLp.toLp_const_smul c n,
      inner_smul_right, e, mul_zero]

/-- The right-hand side of Hörmander's estimate for a regularization `Φ` of the weight `φ` is
bounded by `‖ρ f e^{-φ}‖²`. -/
private theorem lintegral_div_laplacian_le (hφ : Continuous φ) {Φ : ℂ → ℝ} {A : ℝ} (hA : 0 < A)
    (hρ : ∀ z, 0 < massRadius μ z)
    (hΔ : ∀ z, A⁻¹ / massRadius μ z ^ 2 ≤ Laplacian.laplacian Φ z)
    (hΦφ : ∀ z, Real.exp (-2 * Φ z) ≤ Real.exp (2 * A) * Real.exp (-2 * φ z)) {f : ℂ → ℂ}
    (hf : AEStronglyMeasurable (fun z ↦ (massRadius μ z : ℂ) * f z) volume) :
    ∫⁻ z, ‖f z‖ₑ ^ 2 / ENNReal.ofReal (Laplacian.laplacian Φ z) *
        ENNReal.ofReal (Real.exp (-2 * Φ z)) ≤
      ENNReal.ofReal (A * Real.exp (2 * A)) *
        eLpNorm (fun z ↦ (massRadius μ z : ℂ) * f z) 2 (fockMeasure φ) ^ 2 := by
  rw [sq_eLpNorm_fockMeasure hφ hf, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z ↦ ?_
  have hρz := hρ z
  have hΔz : 0 < Laplacian.laplacian Φ z := lt_of_lt_of_le (by positivity) (hΔ z)
  set F := (massRadius μ z : ℂ) * f z with hF
  have h1 : ‖f z‖ ^ 2 / Laplacian.laplacian Φ z * Real.exp (-2 * Φ z) ≤
      A * Real.exp (2 * A) * (‖F‖ ^ 2 * Real.exp (-2 * φ z)) := by
    have e : ‖F‖ = massRadius μ z * ‖f z‖ := by
      rw [hF, norm_mul, norm_real, Real.norm_of_nonneg hρz.le]
    have h2 : ‖f z‖ ^ 2 / Laplacian.laplacian Φ z ≤ A * ‖F‖ ^ 2 := by
      rw [div_le_iff₀ hΔz, e]
      have h3 := mul_le_mul_of_nonneg_left (hΔ z)
        (show 0 ≤ A * (massRadius μ z * ‖f z‖) ^ 2 by positivity)
      refine le_of_eq_of_le ?_ h3
      field_simp
    calc _ ≤ A * ‖F‖ ^ 2 * (Real.exp (2 * A) * Real.exp (-2 * φ z)) :=
          mul_le_mul h2 (hΦφ z) (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  rw [← ofReal_norm (f z), ← ofReal_norm F, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_div_of_pos hΔz,
    ← ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) hΔz.le),
    ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h1

/-- The change of weight back from the regularization `Φ` to `φ`: the norm in `L²(e^{-2φ})` of the
solution given by Hörmander's theorem. -/
private theorem eLpNorm_le_of_lintegral_regularization_le (hφ : Continuous φ) {Φ : ℂ → ℝ} {A : ℝ}
    (hA : 0 < A) (hφΦ : ∀ z, Real.exp (-2 * φ z) ≤ Real.exp (2 * A) * Real.exp (-2 * Φ z))
    {v : ℂ → ℂ} (hv : AEStronglyMeasurable v volume) {N : ℝ≥0∞}
    (h : ∫⁻ z, ‖v z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-2 * Φ z)) ≤
      2 * (ENNReal.ofReal (A * Real.exp (2 * A)) * N ^ 2)) :
    eLpNorm v 2 (fockMeasure φ) ≤ ENNReal.ofReal (√(2 * A) * Real.exp (2 * A)) * N := by
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  have hsq : (√(2 * A) * Real.exp (2 * A)) ^ 2 =
      Real.exp (2 * A) * (2 * (A * Real.exp (2 * A))) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), hsq,
    ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul two_pos.le,
    ENNReal.ofReal_ofNat, sq_eLpNorm_fockMeasure hφ hv]
  calc ∫⁻ z, ‖v z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-2 * φ z))
      ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (2 * A)) *
          (‖v z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-2 * Φ z))) := by
        refine lintegral_mono fun z ↦ ?_
        rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hφΦ z)) _
    _ = ENNReal.ofReal (Real.exp (2 * A)) *
          ∫⁻ z, ‖v z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-2 * Φ z)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (2 * A)) *
          (2 * (ENNReal.ofReal (A * Real.exp (2 * A)) * N ^ 2)) := mul_le_mul_right h _
    _ = _ := by ring

/-- The estimate behind **(6)**: if `f ρ e^{-φ} ∈ L²` then `∂̄u = f` has a canonical solution, and
`‖u e^{-φ}‖₂ ≤ C ‖f ρ e^{-φ}‖₂`. -/
theorem exists_isCanonicalSolution (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ f : ℂ → ℂ, MemLp (fun z ↦ (massRadius μ z : ℂ) * f z) 2 (fockMeasure φ) →
        ∃ u : ℂ → ℂ, IsCanonicalSolution φ f u ∧ eLpNorm u 2 (fockMeasure φ) ≤
          ENNReal.ofReal C * eLpNorm (fun z ↦ (massRadius μ z : ℂ) * f z) 2 (fockMeasure φ) := by
  obtain ⟨Cd', A, hA, hreg⟩ := proposition2_9 Cd
  have : 0 < A := zero_lt_one.trans_le hA
  refine ⟨√(2 * A) * Real.exp (2 * A), by positivity, fun φ μ hφ hd f hf ↦ ?_⟩
  obtain ⟨Φ, hΦ⟩ := hreg φ μ hφ hd
  have hμ := hφ.isDoublingMeasure hd
  have hρ : ∀ z, 0 < massRadius μ z := hμ.massRadius_pos
  have hφc : Continuous φ := hφ.continuous
  set F := fun z ↦ (massRadius μ z : ℂ) * f z
  have hFm : AEStronglyMeasurable F volume :=
    hf.aestronglyMeasurable.mono_ac (volume_absolutelyContinuous_fockMeasure hφc)
  have hfm : AEStronglyMeasurable f volume := by
    have hρi : Continuous fun z ↦ (massRadius μ z : ℂ)⁻¹ :=
      (continuous_ofReal.comp hμ.continuous_massRadius).inv₀
        fun z ↦ ofReal_ne_zero.2 (hρ z).ne'
    refine (hρi.aestronglyMeasurable.mul hFm).congr (.of_forall fun z ↦ ?_)
    exact inv_mul_cancel_left₀ (ofReal_ne_zero.2 (hρ z).ne') (f z)
  have hΦ2 : ContDiff ℝ 2 Φ := hΦ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  have hΔ : ∀ z, 0 < Laplacian.laplacian Φ z := fun z ↦ by
    have := hρ z
    exact lt_of_lt_of_le (by positivity) (hΦ.le_laplacian z)
  have hφΦ (z : ℂ) : Real.exp (-2 * Φ z) ≤ Real.exp (2 * A) * Real.exp (-2 * φ z) ∧
      Real.exp (-2 * φ z) ≤ Real.exp (2 * A) * Real.exp (-2 * Φ z) := by
    obtain ⟨h1, h2⟩ := abs_le.1 (hΦ.abs_sub_le z)
    simp only [← Real.exp_add, Real.exp_le_exp]
    constructor <;> linarith
  set N := eLpNorm F 2 (fockMeasure φ)
  have hNtop : N < ∞ := hf.eLpNorm_lt_top
  have hI := lintegral_div_laplacian_le (μ := μ) hφc this hρ hΦ.le_laplacian
    (fun z ↦ (hφΦ z).1) hFm
  obtain ⟨v, hv, hvle⟩ := theorem2 (f := f) isOpen_univ hΦ2.contDiffOn
    (fun z _ ↦ (hΔ z).le) (by rwa [Measure.restrict_univ])
    (by
      rw [Measure.restrict_univ]
      exact hI.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hNtop)))
  rw [Measure.restrict_univ] at hvle
  have hvm : AEStronglyMeasurable v volume := by
    have := hv.1.aestronglyMeasurable
    rwa [Measure.restrict_univ] at this
  have hvN := eLpNorm_le_of_lintegral_regularization_le hφc this (fun z ↦ (hφΦ z).2) hvm
    (hvle.trans (mul_le_mul_right hI _))
  have hvL : MemLp v 2 (fockMeasure φ) := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
    exact hvN.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hNtop)
  obtain ⟨K, hK, -⟩ := existsUnique_isBergmanKernel hφc
  have hcan := isCanonicalSolution_sub_bergmanProj hφc hK hv
    ((memLp_fockMeasure_iff hφc).1 hvL)
  refine ⟨_, hcan, le_trans ?_ hvN⟩
  rw [eLpNorm_fockMeasure hφc, eLpNorm_fockMeasure hφc]
  exact hcan.minimal v hv

/-- `‖ρ conj(g') f‖ = ‖g' ρ f‖` in `L²(ν)`. -/
private theorem eLpNorm_massRadius_mul_conj_deriv_mul (hg : Differentiable ℂ g) {ν : Measure ℂ}
    {f : ℂ → ℂ} (hf : AEStronglyMeasurable f ν) :
    eLpNorm (fun z ↦ (massRadius μ z : ℂ) * (conj (deriv g z) * f z)) 2 ν =
      eLpNorm (fun z ↦ deriv g z * (massRadius μ z : ℂ) * f z) 2 ν := by
  have hg' : Continuous (deriv g) := hg.contDiff.continuous_deriv (n := 1) le_rfl
  have hρc : Continuous fun z ↦ (massRadius μ z : ℂ) :=
    continuous_ofReal.comp (AnalysisToolkit.continuous_massRadius μ)
  refine eLpNorm_congr_norm_ae (hρc.aestronglyMeasurable.mul
    ((continuous_conj.comp hg').aestronglyMeasurable.mul hf))
    ((hg'.mul hρc).aestronglyMeasurable.mul hf) (.of_forall fun z ↦ ?_)
  simp only [norm_mul, RCLike.norm_conj]
  ring

/-- The estimate **(6)** for a bounded Hankel operator: `‖H f‖ ≤ C ‖g' ρ f‖`. -/
theorem norm_hankel_apply_le (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ g : ℂ → ℂ, Differentiable ℂ g → ∀ T : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ),
        IsHankelOperator φ g T → ∀ f : fockSpace φ,
          eLpNorm (T f) 2 (fockMeasure φ) ≤ ENNReal.ofReal C *
            eLpNorm (fun z ↦ deriv g z * (massRadius μ z : ℂ) * (f : Lp ℂ 2 (fockMeasure φ)) z) 2
              (fockMeasure φ) := by
  obtain ⟨C, hC, h6⟩ := exists_isCanonicalSolution Cd
  refine ⟨C, hC, fun φ μ hφ hd g hg T hT f ↦ ?_⟩
  have hφc : Continuous φ := hφ.continuous
  set G := fun z ↦ deriv g z * (massRadius μ z : ℂ) * (f : Lp ℂ 2 (fockMeasure φ)) z
  by_cases htop : eLpNorm G 2 (fockMeasure φ) = ∞
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hC).ne']
    exact le_top
  set F := fun z ↦ conj (deriv g z) * (f : Lp ℂ 2 (fockMeasure φ)) z
  have hnorm : eLpNorm (fun z ↦ (massRadius μ z : ℂ) * F z) 2 (fockMeasure φ) =
      eLpNorm G 2 (fockMeasure φ) :=
    eLpNorm_massRadius_mul_conj_deriv_mul hg (Lp.aestronglyMeasurable _)
  have hmem : MemLp (fun z ↦ (massRadius μ z : ℂ) * F z) 2 (fockMeasure φ) := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, hnorm]
    exact lt_top_iff_ne_top.2 htop
  obtain ⟨u, hu, hle⟩ := h6 φ μ hφ hd F hmem
  rw [hnorm] at hle
  have hTf := (isHankelOperator_iff_isCanonicalSolution hφ (hT.isSymbol hφ hg) T).1 hT f
  refine le_trans ?_ hle
  rw [eLpNorm_fockMeasure hφc, eLpNorm_fockMeasure hφc]
  exact hTf.minimal u hu.isWeakDbarSol

/-- The lower estimate of the proof of Theorem 3: for a small `α`, the part of the integral of
`|H k_λ|² e^{-2φ}` over `D(λ, α ρ(λ))` is at least `c (|g'(λ)| ρ(λ))²`. -/
theorem le_setLIntegral_hankel_kernel (Cd : ℝ≥0) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ → ∃ c : ℝ, 0 < c ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ),
      IsDoublingWeight φ μ → IsDoublingWith μ Cd → ∀ K, IsBergmanKernel φ K → ∀ g : ℂ → ℂ,
        Differentiable ℂ g → ∀ w : ℂ,
          ENNReal.ofReal (c * (‖deriv g w‖ * massRadius μ w) ^ 2) ≤
            ∫⁻ z in ball w (α * massRadius μ w),
              ‖(conj (g z) - conj (g w)) * normKernel K w z‖ₑ ^ 2 ∂fockMeasure φ := by
  obtain ⟨r, c₁, hr, hc₁, hlow⟩ := le_norm_normKernel Cd
  refine ⟨r, hr, fun α hα hαr ↦ ⟨c₁ ^ 2 * Real.pi * α ^ 4 / 256, by positivity,
    fun φ μ hφ hd K hK g hg w ↦ ?_⟩⟩
  have hρ : 0 < massRadius μ w := (hφ.isDoublingMeasure hd).massRadius_pos w
  set ρ := massRadius μ w with hρdef
  set R := α * ρ with hR
  have hR0 : 0 < R := mul_pos hα hρ
  have hcauchy := ofReal_norm_deriv_sq_le_setLIntegral_ball (a := w) (z := w)
    (g := fun z ↦ g z - g w) hR0 (hg.sub_const _).differentiableOn (mem_ball_self (half_pos hR0))
  rw [deriv_sub_const_fun] at hcauchy
  have hpt : ∀ z ∈ ball w R, ENNReal.ofReal (c₁ ^ 2 / ρ ^ 2) * ENNReal.ofReal (‖g z - g w‖ ^ 2) ≤
      ENNReal.ofReal (Real.exp (-2 * φ z)) *
        ‖(conj (g z) - conj (g w)) * normKernel K w z‖ₑ ^ 2 := by
    intro z hz
    have hk := hlow φ μ hφ hd K hK w z (by
      rw [dist_comm]
      exact (mem_ball.1 hz).trans_le (mul_le_mul_of_nonneg_right hαr hρ.le))
    rw [← hρdef] at hk
    have he : Real.exp (-2 * φ z) * Real.exp (φ z) ^ 2 = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff]
      ring
    have h2 : c₁ ^ 2 / ρ ^ 2 * ‖g z - g w‖ ^ 2 ≤
        Real.exp (-2 * φ z) * (‖g z - g w‖ * ‖normKernel K w z‖) ^ 2 := by
      calc c₁ ^ 2 / ρ ^ 2 * ‖g z - g w‖ ^ 2
          = Real.exp (-2 * φ z) * (‖g z - g w‖ * (c₁ * ρ⁻¹ * Real.exp (φ z))) ^ 2 := by
            linear_combination (-(c₁ ^ 2 / ρ ^ 2 * ‖g z - g w‖ ^ 2)) * he
        _ ≤ _ := by gcongr
    rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm, norm_mul, ← map_sub,
      RCLike.norm_conj, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal h2
  have hsplit : ENNReal.ofReal (c₁ ^ 2 * Real.pi * α ^ 4 / 256 * (‖deriv g w‖ * ρ) ^ 2) =
      ENNReal.ofReal (c₁ ^ 2 / ρ ^ 2) *
        (ENNReal.ofReal (Real.pi * R ^ 4 / 256) * ENNReal.ofReal (‖deriv g w‖ ^ 2)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hR]
    congr 1
    field_simp
  have hone : ENNReal.ofReal (Real.pi * R ^ 4 / 256) *
      ENNReal.ofReal (256 / (Real.pi * R ^ 4)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    congr 1
    field_simp
  have h3 : ENNReal.ofReal (Real.pi * R ^ 4 / 256) * ENNReal.ofReal (‖deriv g w‖ ^ 2) ≤
      ∫⁻ z in ball w R, ENNReal.ofReal (‖g z - g w‖ ^ 2) := by
    refine (mul_le_mul_right hcauchy _).trans_eq ?_
    rw [← mul_assoc, hone, one_mul]
  rw [hsplit, fockMeasure, restrict_withDensity measurableSet_ball,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (by have := hφ.continuous; fun_prop) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (mul_le_mul_right h3 _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_mono' measurableSet_ball hpt

/-- A polynomial with `|p(z)| ≤ C |z|^γ` for `|z| > 1` has degree at most `γ`. -/
private theorem natDegree_le_of_norm_eval_le {p : Polynomial ℂ} {C γ : ℝ} (hp : p ≠ 0)
    (h : ∀ z : ℂ, 1 < ‖z‖ → ‖p.eval z‖ ≤ C * ‖z‖ ^ γ) : (p.natDegree : ℝ) ≤ γ := by
  by_contra hlt
  push Not at hlt
  have h1 := (p.isEquivalent_cobounded_leading_monomial).isBigO_symm
  have h2 : (fun z : ℂ ↦ z ^ p.natDegree) =O[Bornology.cobounded ℂ] fun z ↦ ‖z‖ ^ γ := by
    refine (Asymptotics.isBigO_self_const_mul (Polynomial.leadingCoeff_ne_zero.2 hp) _ _).trans
      (h1.trans (Asymptotics.IsBigO.of_bound C ?_))
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 1] with z hz
    simpa [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) γ)] using h z hz
  obtain ⟨D, hD⟩ := h2.bound
  have h3 : Tendsto (fun z : ℂ ↦ ‖z‖ ^ ((p.natDegree : ℝ) - γ)) (Bornology.cobounded ℂ) atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_norm_cobounded_atTop
  obtain ⟨z, ⟨a, b⟩, c⟩ := ((hD.and (h3.eventually_gt_atTop D)).and
    (tendsto_norm_cobounded_atTop.eventually_gt_atTop 1)).exists
  have hz : 0 < ‖z‖ := by linarith
  rw [norm_pow, Real.norm_of_nonneg (Real.rpow_nonneg hz.le _)] at a
  rw [Real.rpow_sub hz, lt_div_iff₀ (Real.rpow_pos_of_pos hz _), Real.rpow_natCast] at b
  linarith

/-- **The remark after Theorem 3**, corrected: if `ρ(z) ≥ c |z|^{-γ}` for `|z| > 1` and the Hankel
operator is bounded, then `g` is a polynomial of degree at most `γ + 1`. -/
theorem exists_polynomial_of_bounded (hg : Differentiable ℂ g) {B c γ : ℝ} (hc : 0 < c)
    (hγ : 0 ≤ γ) (hρ : ∀ z : ℂ, 1 < ‖z‖ → c / ‖z‖ ^ γ ≤ massRadius μ z)
    (hB : ∀ z, ‖deriv g z‖ * massRadius μ z ≤ B) :
    ∃ P : Polynomial ℂ, (∀ z, g z = P.eval z) ∧ (P.natDegree : ℝ) ≤ γ + 1 := by
  have hB0 : 0 ≤ B := (mul_nonneg (norm_nonneg _) (massRadius_nonneg μ 0)).trans (hB 0)
  set L := B / c with hL
  have hL0 : 0 ≤ L := div_nonneg hB0 hc.le
  have hg' : ∀ z : ℂ, 1 < ‖z‖ → ‖deriv g z‖ ≤ L * ‖z‖ ^ γ := fun z hz ↦ by
    have hz0 : 0 < ‖z‖ ^ γ := Real.rpow_pos_of_pos (by linarith) _
    have h1 := (mul_le_mul_of_nonneg_left (hρ z hz) (norm_nonneg (deriv g z))).trans (hB z)
    rw [← mul_div_assoc, div_le_iff₀ hz0] at h1
    rw [hL, div_mul_eq_mul_div, le_div_iff₀ hc]
    exact h1
  have hdc : Continuous (deriv g) := hg.contDiff.continuous_deriv (n := 1) le_rfl
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hdc.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self zero_le_one))
  have hgrowth : ∀ z : ℂ, 1 ≤ ‖z‖ →
      ‖g z‖ ≤ (‖g 0‖ + M + L) * ‖z‖ ^ (⌈γ⌉₊ + 1) := fun z hz ↦ by
    have h1 : ∀ x ∈ closedBall (0 : ℂ) ‖z‖, ‖deriv g x‖ ≤ M + L * ‖z‖ ^ γ := fun x hx ↦ by
      rw [mem_closedBall_zero_iff] at hx
      rcases le_or_gt ‖x‖ 1 with h | h
      · exact (hM x (mem_closedBall_zero_iff.2 h)).trans
          (le_add_of_nonneg_right (mul_nonneg hL0 (Real.rpow_nonneg (norm_nonneg z) γ)))
      · exact ((hg' x h).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg x) hx hγ) hL0)).trans (le_add_of_nonneg_left hM0)
    have h2 := (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_deriv_le
      (fun x _ ↦ hg x) h1 (mem_closedBall_self (norm_nonneg z))
      (mem_closedBall_zero_iff.2 le_rfl)
    rw [sub_zero] at h2
    have h3 : ‖z‖ ^ γ ≤ ‖z‖ ^ ⌈γ⌉₊ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hz (Nat.le_ceil γ)
    have h5 : ‖z‖ ≤ ‖z‖ ^ (⌈γ⌉₊ + 1) := le_self_pow₀ hz (Nat.succ_ne_zero _)
    have h6 : (1 : ℝ) ≤ ‖z‖ ^ (⌈γ⌉₊ + 1) := hz.trans h5
    calc ‖g z‖ ≤ ‖g 0‖ + ‖g z - g 0‖ := norm_le_norm_add_norm_sub' _ _
      _ ≤ ‖g 0‖ * ‖z‖ ^ (⌈γ⌉₊ + 1) + (M + L * ‖z‖ ^ ⌈γ⌉₊) * ‖z‖ :=
          add_le_add (le_mul_of_one_le_right (norm_nonneg _) h6)
            (h2.trans (by gcongr))
      _ = ‖g 0‖ * ‖z‖ ^ (⌈γ⌉₊ + 1) + M * ‖z‖ + L * ‖z‖ ^ (⌈γ⌉₊ + 1) := by ring
      _ ≤ ‖g 0‖ * ‖z‖ ^ (⌈γ⌉₊ + 1) + M * ‖z‖ ^ (⌈γ⌉₊ + 1) + L * ‖z‖ ^ (⌈γ⌉₊ + 1) := by
          gcongr
      _ = _ := by ring
  obtain ⟨P, -, hP⟩ := hg.exists_eq_polynomial_eval_of_isBigO_pow (n := ⌈γ⌉₊ + 1) (by
    refine Asymptotics.IsBigO.of_bound (‖g 0‖ + M + L) ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with z hz
    rw [norm_pow]
    exact hgrowth z hz)
  refine ⟨P, fun z ↦ congrFun hP z, ?_⟩
  by_cases h0 : P.natDegree = 0
  · rw [h0, Nat.cast_zero]
    linarith
  have hP' : P.derivative ≠ 0 := fun h ↦
    h0 (Polynomial.derivative_eq_zero.1 h)
  have hdeg := natDegree_le_of_norm_eval_le hP' (C := L) (γ := γ) fun z hz ↦ by
    have := hg' z hz
    rwa [hP, Polynomial.deriv] at this
  rw [Polynomial.natDegree_eq_of_degree_eq_some
    (Polynomial.degree_derivative h0),
    Nat.cast_sub (Nat.one_le_iff_ne_zero.2 h0), Nat.cast_one] at hdeg
  linarith

/-- The first half of Theorem 3: `sup |g'| ρ ≤ C ‖T‖`. -/
private theorem norm_deriv_mul_massRadius_le (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ g : ℂ → ℂ, Differentiable ℂ g → ∀ T : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ),
        IsHankelOperator φ g T → ∀ w, ‖deriv g w‖ * massRadius μ w ≤ C * ‖T‖ := by
  obtain ⟨α₀, hα₀, h⟩ := le_setLIntegral_hankel_kernel Cd
  obtain ⟨c, hc, hle⟩ := h α₀ hα₀ le_rfl
  refine ⟨(√c)⁻¹, inv_pos.2 (Real.sqrt_pos.2 hc), fun φ μ hφ hd g hg T hT w ↦ ?_⟩
  obtain ⟨K, hK, -⟩ := existsUnique_isBergmanKernel hφ.continuous
  set k := kernelVec hφ hK w
  have hk : (k : Lp ℂ 2 (fockMeasure φ)) =ᵐ[fockMeasure φ] normKernel K w :=
    coeFn_kernelVec hφ hK w
  have hTk := hT.apply_normKernel hφ hK hg w hk
  have h1 : ENNReal.ofReal (c * (‖deriv g w‖ * massRadius μ w) ^ 2) ≤
      ENNReal.ofReal (‖T‖ ^ 2) := by
    refine (hle φ μ hφ hd K hK g hg w).trans ((setLIntegral_le_lintegral _ _).trans ?_)
    have e : ∫⁻ z, ‖(conj (g z) - conj (g w)) * normKernel K w z‖ₑ ^ 2 ∂fockMeasure φ =
        ‖T k‖ₑ ^ 2 := by
      rw [Lp.eNorm_def, TauCeti.eLpNorm_two_sq_eq_lintegral (Lp.aestronglyMeasurable _)]
      refine lintegral_congr_ae ?_
      filter_upwards [hTk] with z hz
      rw [hz]
    rw [e, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg T)]
    have h2 : ‖T k‖ ≤ ‖T‖ := (T.le_opNorm k).trans_eq (by rw [norm_kernelVec, mul_one])
    exact pow_le_pow_left (ENNReal.ofReal_le_ofReal h2) 2
  rw [ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at h1
  have h3 : √c * (‖deriv g w‖ * massRadius μ w) ≤ ‖T‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero T.opNorm_nonneg ?_
    rwa [mul_pow, Real.sq_sqrt hc.le]
  rw [inv_mul_eq_div, le_div_iff₀' (Real.sqrt_pos.2 hc)]
  exact h3

/-- If `|g'| ρ ≤ B`, then `‖g' ρ f‖ ≤ B ‖f‖`. -/
private theorem eLpNorm_deriv_mul_massRadius_mul_le (hg : Differentiable ℂ g) {B : ℝ}
    (hB : ∀ z, ‖deriv g z‖ * massRadius μ z ≤ B) {ν : Measure ℂ} {f : ℂ → ℂ}
    (hf : AEStronglyMeasurable f ν) :
    eLpNorm (fun z ↦ deriv g z * (massRadius μ z : ℂ) * f z) 2 ν ≤
      ENNReal.ofReal B * eLpNorm f 2 ν := by
  have hg' : Continuous (deriv g) := hg.contDiff.continuous_deriv (n := 1) le_rfl
  have hρc : Continuous fun z ↦ (massRadius μ z : ℂ) :=
    continuous_ofReal.comp (AnalysisToolkit.continuous_massRadius μ)
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hg'.mul hρc).aestronglyMeasurable.mul hf)
    (.of_forall fun z ↦ ?_) 2
  simp only [Pi.mul_apply]
  rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (massRadius_nonneg μ z)]
  exact mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _)

/-- `‖x‖ₑ ≤ c ‖y‖ₑ` with `c ≥ 0` is `‖x‖ ≤ c ‖y‖`. -/
private theorem norm_le_mul_of_eNorm_le {E F : Type*} [SeminormedAddGroup E]
    [SeminormedAddGroup F] {x : E} {y : F} {c : ℝ} (hc : 0 ≤ c)
    (h : ‖x‖ₑ ≤ ENNReal.ofReal c * ‖y‖ₑ) : ‖x‖ ≤ c * ‖y‖ := by
  rwa [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hc,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (norm_nonneg _))] at h

/-- The second half of Theorem 3: `‖T‖ ≤ C sup |g'| ρ`. -/
private theorem opNorm_le_of_norm_deriv_mul_massRadius_le (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ g : ℂ → ℂ, Differentiable ℂ g → ∀ T : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ),
        IsHankelOperator φ g T → ∀ B : ℝ, (∀ z, ‖deriv g z‖ * massRadius μ z ≤ B) →
          ‖T‖ ≤ C * B := by
  obtain ⟨C, hC, h⟩ := norm_hankel_apply_le Cd
  refine ⟨C, hC, fun φ μ hφ hd g hg T hT B hB ↦ ?_⟩
  have hB0 : 0 ≤ B := (mul_nonneg (norm_nonneg _) (massRadius_nonneg μ 0)).trans (hB 0)
  refine T.opNorm_le_bound (mul_nonneg hC.le hB0) fun f ↦ ?_
  refine norm_le_mul_of_eNorm_le (mul_nonneg hC.le hB0) ?_
  change ‖T f‖ₑ ≤ ENNReal.ofReal (C * B) * ‖(f : Lp ℂ 2 (fockMeasure φ))‖ₑ
  rw [Lp.eNorm_def, Lp.eNorm_def, ENNReal.ofReal_mul hC.le, mul_assoc]
  exact (h φ μ hφ hd g hg T hT f).trans (mul_le_mul_right
    (eLpNorm_deriv_mul_massRadius_mul_le hg hB (Lp.aestronglyMeasurable _)) _)

/-- If `|g'| ρ` is bounded for a doubling measure, then `g` is a polynomial. -/
private theorem exists_polynomial_of_norm_deriv_mul_massRadius_le {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) (hg : Differentiable ℂ g) {B : ℝ}
    (hB : ∀ z, ‖deriv g z‖ * massRadius μ z ≤ B) :
    ∃ P : Polynomial ℂ, ∀ z, g z = P.eval z := by
  obtain ⟨C, β, γ, hC, -, -, hγ, h2⟩ := massRadius_growth hμ
  obtain ⟨P, hP, -⟩ := exists_polynomial_of_bounded hg (inv_pos.2 hC) hγ.le
    (fun z hz ↦ by simpa [div_eq_mul_inv] using (h2 z hz).1) hB
  exact ⟨P, hP⟩

/-- **Theorem 3**: the Hankel operator with symbol `ḡ` extends to a bounded operator on `F²_φ` if
and only if `|g'| ρ` is bounded. -/
theorem theorem3 (hφ : IsDoublingWeight φ μ) (hg : Differentiable ℂ g) :
    (∃ T : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ), IsHankelOperator φ g T) ↔
      ∃ B : ℝ, ∀ z, ‖deriv g z‖ * massRadius μ z ≤ B := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  have hμ := hφ.isDoublingMeasure hd
  constructor
  · rintro ⟨T, hT⟩
    obtain ⟨C, -, h⟩ := norm_deriv_mul_massRadius_le Cd
    exact ⟨C * ‖T‖, h φ μ hφ hd g hg T hT⟩
  rintro ⟨B, hB⟩
  have hφc : Continuous φ := hφ.continuous
  -- `g` is a polynomial, hence a symbol
  have hsym : IsSymbol φ g := by
    obtain ⟨P, hP⟩ := exists_polynomial_of_norm_deriv_mul_massRadius_le hμ hg hB
    rw [funext hP]
    exact isSymbol_polynomial hφ P
  obtain ⟨C, hC, h6⟩ := exists_isCanonicalSolution Cd
  set F : fockSpace φ → ℂ → ℂ := fun f z ↦
    conj (deriv g z) * (f : Lp ℂ 2 (fockMeasure φ)) z with hF
  have hbound : ∀ f : fockSpace φ,
      eLpNorm (fun z ↦ (massRadius μ z : ℂ) * F f z) 2 (fockMeasure φ) ≤
        ENNReal.ofReal B * eLpNorm (f : Lp ℂ 2 (fockMeasure φ)) 2 (fockMeasure φ) := by
    intro f
    have hfm := Lp.aestronglyMeasurable (f : Lp ℂ 2 (fockMeasure φ))
    exact (eLpNorm_massRadius_mul_conj_deriv_mul hg hfm).trans_le
      (eLpNorm_deriv_mul_massRadius_mul_le hg hB hfm)
  have hex : ∀ f : fockSpace φ, ∃ u : ℂ → ℂ, IsCanonicalSolution φ (F f) u ∧
      eLpNorm u 2 (fockMeasure φ) ≤
        ENNReal.ofReal C * eLpNorm (fun z ↦ (massRadius μ z : ℂ) * F f z) 2 (fockMeasure φ) := by
    refine fun f ↦ h6 φ μ hφ hd (F f) ?_
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
    exact (hbound f).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp _).eLpNorm_lt_top)
  choose u hu hule using hex
  have humem : ∀ f, MemLp (u f) 2 (fockMeasure φ) := fun f ↦
    (memLp_fockMeasure_iff hφc).2 (hu f).memLp
  have hac := volume_absolutelyContinuous_fockMeasure hφc
  have hac' := fockMeasure_absolutelyContinuous φ
  let Tl : fockSpace φ →ₗ[ℂ] Lp ℂ 2 (fockMeasure φ) :=
    { toFun := fun f ↦ (humem f).toLp
      map_add' := fun f₁ f₂ ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (hac'.ae_eq ((hu (f₁ + f₂)).ae_eq hφc
          ((isCanonicalSolution_add hφc (hu f₁) (hu f₂)).congr_ae (hac.ae_eq ?_) .rfl)))
        filter_upwards [Lp.coeFn_add (f₁ : Lp ℂ 2 (fockMeasure φ)) f₂] with z hz
        simp only [hF, Submodule.coe_add, hz, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (hac'.ae_eq ((hu (c • f)).ae_eq hφc
          ((isCanonicalSolution_const_smul hφc c (hu f)).congr_ae (hac.ae_eq ?_) .rfl)))
        filter_upwards [Lp.coeFn_smul c (f : Lp ℂ 2 (fockMeasure φ))] with z hz
        simp only [hF, SetLike.val_smul, hz, Pi.smul_apply, smul_eq_mul]
        ring }
  have hB0 : 0 ≤ B := (mul_nonneg (norm_nonneg _) (massRadius_nonneg μ 0)).trans (hB 0)
  have hTl : ∀ f, ‖Tl f‖ ≤ C * B * ‖f‖ := fun f ↦ by
    refine norm_le_mul_of_eNorm_le (mul_nonneg hC.le hB0) ?_
    change ‖(humem f).toLp‖ₑ ≤ ENNReal.ofReal (C * B) * ‖(f : Lp ℂ 2 (fockMeasure φ))‖ₑ
    rw [Lp.eNorm_toLp, Lp.eNorm_def, ENNReal.ofReal_mul hC.le, mul_assoc]
    exact (hule f).trans (mul_le_mul_right (hbound f) _)
  refine ⟨Tl.mkContinuous _ hTl,
    (isHankelOperator_iff_isCanonicalSolution hφ hsym _).2 fun f ↦ ?_⟩
  exact (hu f).congr_ae .rfl (hac.ae_eq (humem f).coeFn_toLp.symm)

/-- The norm of the Hankel operator is comparable to `sup |g'| ρ`, with constants that depend only
on the doubling constant. -/
theorem theorem3_norm (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ g : ℂ → ℂ, Differentiable ℂ g → ∀ T : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ),
        IsHankelOperator φ g T →
          (∀ z, ‖deriv g z‖ * massRadius μ z ≤ C * ‖T‖) ∧
            ∀ B : ℝ, (∀ z, ‖deriv g z‖ * massRadius μ z ≤ B) → ‖T‖ ≤ C * B := by
  obtain ⟨C₁, hC₁, h₁⟩ := norm_deriv_mul_massRadius_le Cd
  obtain ⟨C₂, -, h₂⟩ := opNorm_le_of_norm_deriv_mul_massRadius_le Cd
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun φ μ hφ hd g hg T hT ↦
    ⟨fun z ↦ ?_, fun B hB ↦ ?_⟩⟩
  · exact (h₁ φ μ hφ hd g hg T hT z).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) T.opNorm_nonneg)
  · exact (h₂ φ μ hφ hd g hg T hT B hB).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      ((mul_nonneg (norm_nonneg _) (massRadius_nonneg μ 0)).trans (hB 0)))

/-- The symbol of a bounded Hankel operator is a polynomial. -/
theorem IsHankelOperator.exists_polynomial (hφ : IsDoublingWeight φ μ) (hg : Differentiable ℂ g)
    {T : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ)} (hT : IsHankelOperator φ g T) :
    ∃ P : Polynomial ℂ, ∀ z, g z = P.eval z := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨B, hB⟩ := (theorem3 hφ hg).1 ⟨T, hT⟩
  exact exists_polynomial_of_norm_deriv_mul_massRadius_le (hφ.isDoublingMeasure hd) hg hB

/-- **The remark after Theorem 3**, corrected: if the Hankel operator is bounded and `g` is not
constant, then `ρ` is bounded. -/
theorem massRadius_bounded_of_bounded_hankel (hφ : IsDoublingWeight φ μ) (hg : Differentiable ℂ g)
    (hne : ¬ ∃ a, ∀ z, g z = a) {B : ℝ} (hB : ∀ z, ‖deriv g z‖ * massRadius μ z ≤ B) :
    ∃ B' : ℝ, ∀ z, massRadius μ z ≤ B' := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  have hμ := hφ.isDoublingMeasure hd
  obtain ⟨P, hP⟩ := exists_polynomial_of_norm_deriv_mul_massRadius_le hμ hg hB
  have hP0 : P.natDegree ≠ 0 := fun h0 ↦ by
    obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.1 h0
    exact hne ⟨a, fun z ↦ by rw [hP, ← ha, Polynomial.eval_C]⟩
  have hP' : P.derivative ≠ 0 := fun h ↦
    hP0 (Polynomial.derivative_eq_zero.1 h)
  -- `|g'|` is bounded below outside a compact set
  have hlow : ∃ c : ℝ, 0 < c ∧ ∀ᶠ z in Bornology.cobounded ℂ, c ≤ ‖P.derivative.eval z‖ := by
    by_cases h : 0 < P.derivative.degree
    · exact ⟨1, one_pos, (P.derivative.tendsto_norm_atTop h
        tendsto_norm_cobounded_atTop).eventually_ge_atTop 1⟩
    · obtain ⟨a, ha⟩ : ∃ a, P.derivative = Polynomial.C a :=
        ⟨_, Polynomial.eq_C_of_degree_le_zero (not_lt.1 h)⟩
      refine ⟨‖a‖, norm_pos_iff.2 fun h0 ↦ hP' (by rw [ha, h0, map_zero]),
        .of_forall fun z ↦ by rw [ha, Polynomial.eval_C]⟩
  obtain ⟨c, hc, hev⟩ := hlow
  obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1 hev
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    hμ.continuous_massRadius.continuousOn
  refine ⟨max M (B / c), fun z ↦ ?_⟩
  rcases le_or_gt ‖z‖ R with hz | hz
  · exact ((Real.le_norm_self _).trans (hM z (mem_closedBall_zero_iff.2 hz))).trans
      (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have hd : deriv g z = P.derivative.eval z := by
      rw [show g = fun w ↦ P.eval w from funext hP, Polynomial.deriv]
    rw [le_div_iff₀' hc]
    exact (mul_le_mul_of_nonneg_right (hd ▸ hR hz.le) (massRadius_nonneg μ z)).trans (hB z)

end FockHankel
