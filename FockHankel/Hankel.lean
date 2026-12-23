/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHankel.Preliminaries

/-!
# Hankel operators with anti-analytic symbols (Section 3)

The normalized kernels `k_λ` span a dense subspace of `F²_φ`, polynomials are symbols, and the
formula (5) `H k_λ = (ḡ - conj g(λ)) k_λ`. A bounded operator `T` extends the Hankel operator with
symbol `ḡ` if and only if `T f` is the canonical solution of `∂̄u = conj(g') f` for all `f ∈ F²_φ`
(`isHankelOperator_iff_isCanonicalSolution`); for `g(z) = z` this says that the restriction to
`F²_φ` of the canonical solution operator is the Hankel operator with symbol `z̄`. -/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

@[expose] public noncomputable section

namespace FockHankel

variable {φ : ℂ → ℝ} {μ : Measure ℂ} {K : ℂ → ℂ → ℂ} {g : ℂ → ℂ}

/-- `F²_φ` is the weighted Bergman space of `ℂ` of Tau Ceti for the measure `e^{-2φ} dm`. -/
theorem fockSpace_eq_weightedBergmanSpace (φ : ℂ → ℝ) :
    fockSpace φ = TauCeti.weightedBergmanSpace ℂ ⊤ (fockMeasure φ) := by
  ext f
  rw [TauCeti.mem_weightedBergmanSpace_iff, TopologicalSpace.Opens.coe_top]
  simp only [differentiableOn_univ]
  rfl

/-- `F²_φ` is a Hilbert space. -/
theorem completeSpace_fockSpace (hφ : IsDoublingWeight φ μ) : CompleteSpace (fockSpace φ) := by
  rw [fockSpace_eq_weightedBergmanSpace]
  have := isBergmanMeasure_fockMeasure hφ.continuous
  infer_instance

/-- The normalized reproducing kernel `k_w` as an element of `F²_φ`. -/
def kernelVec (hφ : IsDoublingWeight φ μ) (hK : IsBergmanKernel φ K) (w : ℂ) : fockSpace φ :=
  ⟨((memFock_two_iff hφ.continuous).1 (memFock_normKernel hφ hK w).1).2.toLp _,
    normKernel K w, (memFock_normKernel hφ hK w).1.1, MemLp.coeFn_toLp _⟩

/-- `kernelVec` is the class of `k_w`. -/
theorem coeFn_kernelVec (hφ : IsDoublingWeight φ μ) (hK : IsBergmanKernel φ K) (w : ℂ) :
    (kernelVec hφ hK w : Lp ℂ 2 (fockMeasure φ)) =ᵐ[fockMeasure φ] normKernel K w := by
  exact MemLp.coeFn_toLp ((memFock_two_iff hφ.continuous).1 (memFock_normKernel hφ hK w).1).2

/-- `k_w` is a unit vector. -/
theorem norm_kernelVec (hφ : IsDoublingWeight φ μ) (hK : IsBergmanKernel φ K) (w : ℂ) :
    ‖kernelVec hφ hK w‖ = 1 := by
  change ‖((memFock_two_iff hφ.continuous).1 (memFock_normKernel hφ hK w).1).2.toLp _‖ = 1
  rw [Lp.norm_toLp, eLpNorm_fockMeasure hφ.continuous, (memFock_normKernel hφ hK w).2,
    ENNReal.toReal_one]

/-- The reproducing formula: `⟨f, k_w⟩ = f(w) / √K(w, w)`. -/
theorem inner_kernelVec (hφ : IsDoublingWeight φ μ) (hK : IsBergmanKernel φ K) (w : ℂ)
    {f : fockSpace φ} {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    (hf : (f : Lp ℂ 2 (fockMeasure φ)) =ᵐ[fockMeasure φ] h) :
    ⟪kernelVec hφ hK w, f⟫_ℂ = h w / (Real.sqrt ‖K w w‖ : ℂ) := by
  have hφc := hφ.continuous
  have hk := ((memFock_two_iff hφc).1 (memFock_normKernel hφ hK w).1).2
  have hm : MemLp h 2 (fockMeasure φ) := (Lp.memLp (f : Lp ℂ 2 (fockMeasure φ))).ae_eq hf
  have hfL : (f : Lp ℂ 2 (fockMeasure φ)) = hm.toLp h := Lp.ext (hf.trans hm.coeFn_toLp.symm)
  change ⟪hk.toLp _, (f : Lp ℂ 2 (fockMeasure φ))⟫_ℂ = _
  rw [hfL, inner_toLp_fockMeasure hφc,
    hK.reproducing h ((memFock_two_iff hφc).2 ⟨hh, hm⟩) w, ← integral_div]
  congr 1
  ext z
  rw [normKernel, map_div₀, hK.conj_symm, conj_ofReal]
  ring

private theorem sqrt_kernel_ne_zero (hφ : IsDoublingWeight φ μ) (hK : IsBergmanKernel φ K)
    (w : ℂ) : (Real.sqrt ‖K w w‖ : ℂ) ≠ 0 := by
  intro h0
  have h : kernelVec hφ hK w = 0 := by
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [coeFn_kernelVec hφ hK w, Lp.coeFn_zero ℂ 2 (fockMeasure φ)] with z h1 h2
    rw [h1, ZeroMemClass.coe_zero, h2, normKernel, h0, div_zero, Pi.zero_apply]
  simpa [h] using norm_kernelVec hφ hK w

/-- The span of the normalized kernels is dense in `F²_φ`. -/
theorem dense_span_kernelVec (hφ : IsDoublingWeight φ μ) (hK : IsBergmanKernel φ K) :
    Dense (Submodule.span ℂ (range (kernelVec hφ hK)) : Set (fockSpace φ)) := by
  have := completeSpace_fockSpace hφ
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro f hf
  obtain ⟨h, hh, hfh⟩ := f.property
  have h0 : h = 0 := by
    funext w
    have := inner_kernelVec hφ hK w hh hfh
    rw [Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (mem_range_self w)) hf,
      eq_comm, div_eq_zero_iff] at this
    exact this.resolve_right (sqrt_kernel_ne_zero hφ hK w)
  refine Subtype.ext (Lp.ext ?_)
  rw [h0] at hfh
  exact hfh.trans (Lp.coeFn_zero ℂ 2 (fockMeasure φ)).symm

/-- The span of the normalized kernels `k_w` is dense in `F²_φ`. -/
theorem dense_span_normKernel (hφ : IsDoublingWeight φ μ) (hK : IsBergmanKernel φ K) :
    Dense (Submodule.span ℂ {k : fockSpace φ | ∃ w,
      (k : Lp ℂ 2 (fockMeasure φ)) =ᵐ[fockMeasure φ] normKernel K w} : Set (fockSpace φ)) := by
  refine (dense_span_kernelVec hφ hK).mono (Submodule.span_mono ?_)
  rintro _ ⟨w, rfl⟩
  exact ⟨w, coeFn_kernelVec hφ hK w⟩

/-- Polynomials are symbols. -/
theorem isSymbol_polynomial (hφ : IsDoublingWeight φ μ) (P : Polynomial ℂ) :
    IsSymbol φ fun z ↦ P.eval z := by
  have hφc := hφ.continuous
  refine ⟨P.differentiable, fun K hK w ↦ ?_⟩
  obtain ⟨Cd, hd⟩ := hφ.doubling
  have hμ := hφ.isDoublingMeasure hd
  obtain ⟨C, ε, hC, hε, -, Hk⟩ := norm_normKernel_le Cd
  set n := P.natDegree
  have hk := ((memFock_two_iff hφc).1 (memFock_normKernel hφ hK w).1).1
  -- the growth of `P` around `w`
  obtain ⟨A, hA, HP⟩ : ∃ A : ℝ, 0 ≤ A ∧ ∀ z, ‖P.eval z‖ ^ 2 ≤ A * (1 + dist z w ^ (2 * n)) := by
    set B := ∑ i ∈ Finset.range (n + 1), ‖P.coeff i‖ with hB
    have : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    refine ⟨(B * (1 + ‖w‖) ^ n) ^ 2 * 2 ^ (2 * n), by positivity, fun z ↦ ?_⟩
    have hz : ‖z‖ ≤ ‖w‖ + dist z w := by
      rw [dist_eq_norm]
      exact norm_le_norm_add_norm_sub' z w
    have h1 : ‖P.eval z‖ ≤ B * (1 + ‖w‖) ^ n * (1 + dist z w) ^ n := by
      have h2 : ‖P.eval z‖ ≤ B * (1 + ‖z‖) ^ n := by
        rw [Polynomial.eval_eq_sum_range, hB, Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
        rw [norm_mul, norm_pow]
        gcongr
        calc ‖z‖ ^ i ≤ (1 + ‖z‖) ^ i := by gcongr; linarith
          _ ≤ (1 + ‖z‖) ^ n :=
              pow_le_pow_right₀ (by linarith [norm_nonneg z]) (Finset.mem_range_succ_iff.1 hi)
      refine h2.trans ?_
      rw [mul_assoc, ← mul_pow]
      gcongr
      nlinarith [norm_nonneg w, dist_nonneg (x := z) (y := w)]
    have h3 : (1 + dist z w) ^ (2 * n) ≤ 2 ^ (2 * n) * (1 + dist z w ^ (2 * n)) := by
      refine (add_pow_le zero_le_one dist_nonneg _).trans ?_
      rw [one_pow]
      gcongr
      exacts [one_le_two, Nat.sub_le _ _]
    calc ‖P.eval z‖ ^ 2 ≤ (B * (1 + ‖w‖) ^ n * (1 + dist z w) ^ n) ^ 2 := by gcongr
      _ = (B * (1 + ‖w‖) ^ n) ^ 2 * (1 + dist z w) ^ (2 * n) := by
          rw [mul_pow, ← pow_mul (1 + dist z w), mul_comm n]
      _ ≤ (B * (1 + ‖w‖) ^ n) ^ 2 * (2 ^ (2 * n) * (1 + dist z w ^ (2 * n))) := by gcongr
      _ = _ := by ring
  -- the integrals of Lemma 5
  set W : ℝ → ℂ → ℝ≥0∞ := fun k z ↦
    ENNReal.ofReal (dist z w ^ k / Real.exp (phiDist μ z w ^ ε)) with hW
  set ρ2 : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal ((massRadius μ z ^ 2)⁻¹) with hρ2
  have hρm : Measurable ρ2 :=
    ((hμ.continuous_massRadius.measurable.pow_const 2).inv).ennreal_ofReal
  have hfin : ∀ k : ℝ, 0 ≤ k → ∫⁻ z, ρ2 z * W k z < ∞ := by
    intro k hk0
    obtain ⟨C₅, -, H5⟩ := lemma5 Cd hε hk0
    have h := (H5 μ hμ w).2
    rw [sigmaMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hρm
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at h
    exact h.trans_lt ENNReal.ofReal_lt_top
  have hW0 : Measurable fun z ↦ ρ2 z * W 0 z := by
    refine hρm.mul (Measurable.ennreal_ofReal ?_)
    have := (continuous_phiDist hμ).comp (continuous_id.prodMk (continuous_const (y := w)))
    have hc : Continuous fun z ↦ phiDist μ z w := this
    simp only [Real.rpow_zero]
    exact measurable_const.div
      (Real.continuous_exp.measurable.comp (hc.measurable.pow_const ε))
  rw [memLp_fockMeasure_iff hφc]
  have hcont : Continuous fun z ↦
      conj (P.eval z) * normKernel K w z * (Real.exp (-φ z) : ℂ) := by
    have := P.continuous
    have := hk.continuous
    fun_prop
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  refine ⟨(hcont.norm.pow 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)]
  have hle : ∀ z, ENNReal.ofReal (‖conj (P.eval z) * normKernel K w z *
      (Real.exp (-φ z) : ℂ)‖ ^ 2) ≤
      ENNReal.ofReal (C ^ 2 * A) * (ρ2 z * W 0 z + ρ2 z * W (2 * n : ℕ) z) := by
    intro z
    have hρ := hμ.massRadius_pos z
    set E := Real.exp (-phiDist μ z w ^ ε) with hE
    have hE1 : E ≤ 1 := by
      rw [hE, Real.exp_le_one_iff, neg_nonpos]
      exact Real.rpow_nonneg (phiDist_nonneg _ _ _) _
    have h1 : ‖normKernel K w z‖ * Real.exp (-φ z) ≤ C * (massRadius μ z)⁻¹ * E := by
      refine (mul_le_mul_of_nonneg_right (Hk φ μ hφ hd K hK w z) (Real.exp_pos _).le).trans_eq ?_
      rw [Real.exp_neg (φ z), ← hE]
      field_simp
    have h2 : ‖conj (P.eval z) * normKernel K w z * (Real.exp (-φ z) : ℂ)‖ ^ 2 ≤
        C ^ 2 * A * ((massRadius μ z ^ 2)⁻¹ * E + (massRadius μ z ^ 2)⁻¹ *
          (dist z w ^ (2 * n) * E)) := by
      rw [norm_mul, norm_mul, RCLike.norm_conj, norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc, mul_pow]
      have h3 : (‖normKernel K w z‖ * Real.exp (-φ z)) ^ 2 ≤
          C ^ 2 * (massRadius μ z ^ 2)⁻¹ * E := by
        refine (pow_le_pow_left₀ (by positivity) h1 2).trans ?_
        rw [mul_pow, mul_pow, inv_pow]
        gcongr
        rw [sq]
        exact mul_le_of_le_one_left (Real.exp_pos _).le hE1
      refine (mul_le_mul (HP z) h3 (by positivity) (by positivity)).trans_eq ?_
      ring
    refine (ENNReal.ofReal_le_ofReal h2).trans_eq ?_
    have e : ∀ m : ℕ, ρ2 z * W m z =
        ENNReal.ofReal ((massRadius μ z ^ 2)⁻¹ * (dist z w ^ m * E)) := by
      intro m
      simp only [hρ2, hW]
      rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_natCast, div_eq_mul_inv,
        ← Real.exp_neg, ← hE]
    have e0 := e 0
    rw [Nat.cast_zero, pow_zero, one_mul] at e0
    rw [e0, e (2 * n), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
  refine (lintegral_mono hle).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hW0]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.2 ⟨hfin 0 le_rfl, hfin _ (Nat.cast_nonneg _)⟩)

/-- Two functions which agree `e^{-2φ} dm`-a.e. agree `dm`-a.e. -/
private theorem ae_volume (hφ : Continuous φ) {a b : ℂ → ℂ} (h : a =ᵐ[fockMeasure φ] b) :
    a =ᵐ[volume] b :=
  (volume_absolutelyContinuous_fockMeasure hφ).ae_eq h

private theorem mem_orthogonal_fockSpace_iff (hφ : Continuous φ) (u : Lp ℂ 2 (fockMeasure φ)) :
    u ∈ (fockSpace φ)ᗮ ↔
      ∀ h, MemFock φ 2 h → ∫ z, u z * conj (h z) * (Real.exp (-2 * φ z) : ℂ) = 0 := by
  have key : ∀ (h : ℂ → ℂ) (hm : MemLp h 2 (fockMeasure φ)),
      ⟪hm.toLp h, u⟫_ℂ = ∫ z, u z * conj (h z) * (Real.exp (-2 * φ z) : ℂ) := by
    intro h hm
    conv_lhs => rw [← Lp.toLp_coeFn u (Lp.memLp u)]
    rw [inner_toLp_fockMeasure hφ]
  rw [Submodule.mem_orthogonal]
  constructor
  · intro H h hh
    have hm := ((memFock_two_iff hφ).1 hh).2
    rw [← key h hm]
    exact H _ ⟨h, hh.1, hm.coeFn_toLp⟩
  · rintro H v ⟨h, hh, hv⟩
    have hm : MemLp h 2 (fockMeasure φ) := (Lp.memLp v).ae_eq hv
    have e : v = hm.toLp h := Lp.ext (hv.trans hm.coeFn_toLp.symm)
    rw [e, key h hm]
    exact H h ((memFock_two_iff hφ).2 ⟨hh, hm⟩)

private theorem isCanonicalSolution_coeFn_iff (hφ : Continuous φ) {F : ℂ → ℂ}
    (u : Lp ℂ 2 (fockMeasure φ)) :
    IsCanonicalSolution φ F u ↔ IsWeakDbarSol univ u F ∧ u ∈ (fockSpace φ)ᗮ := by
  rw [isCanonicalSolution_iff hφ, mem_orthogonal_fockSpace_iff hφ,
    and_iff_right ((memLp_fockMeasure_iff hφ).1 (Lp.memLp u))]

/-- The decomposition `ḡ f = u + h` with `u ⟂ F²_φ` and `h ∈ F²_φ` is unique. -/
private theorem IsHankelValue.eq {f u u' : Lp ℂ 2 (fockMeasure φ)} (hu : IsHankelValue φ g f u)
    (hu' : IsHankelValue φ g f u') : u = u' := by
  obtain ⟨h1, k, hk, e⟩ := hu
  obtain ⟨h1', k', hk', e'⟩ := hu'
  have hd : u - u' = k' - k := by
    refine Lp.ext ?_
    filter_upwards [e, e', Lp.coeFn_sub u u', Lp.coeFn_sub k' k] with z a b c d
    rw [c, d, Pi.sub_apply, Pi.sub_apply, a, b]
    ring
  have h0 : u - u' ∈ fockSpace φ ⊓ (fockSpace φ)ᗮ :=
    ⟨hd ▸ sub_mem hk' hk, sub_mem h1 h1'⟩
  rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at h0

/-- `∂̄(ḡ h) = conj(g') h` for entire `g` and `h`. -/
private theorem isWeakDbarSol_conj_mul (hg : Differentiable ℂ g) {h : ℂ → ℂ}
    (hh : Differentiable ℂ h) :
    IsWeakDbarSol univ (fun z ↦ conj (g z) * h z) (fun z ↦ conj (deriv g z) * h z) := by
  have hgR : ContDiff ℝ 1 g := hg.contDiff.restrict_scalars ℝ
  have hhR : ContDiff ℝ 1 h := hh.contDiff.restrict_scalars ℝ
  have hc : ContDiff ℝ 1 fun z ↦ conj (g z) := conjCLE.contDiff.comp hgR
  have H := isWeakDbarSol_of_contDiffOn isOpen_univ (hc.mul hhR).contDiffOn
  refine H.congr MeasurableSet.univ (eqOn_refl _ _) fun z _ ↦ ?_
  rw [dbar_mul (hc.differentiable one_ne_zero z) (hhR.differentiable one_ne_zero z),
    dbar_conj, dz_eq_deriv (hg z), dbar_eq_zero_of_differentiableAt (hh z), mul_zero, add_zero]

/-- Integration of `u ∈ L²(e^{-2φ})` against a test function is an inner product. -/
private theorem exists_inner_eq_integral_mul (hφ : Continuous φ) {β : ℂ → ℂ} (hβ : Continuous β)
    (hc : HasCompactSupport β) :
    ∃ b : Lp ℂ 2 (fockMeasure φ), ∀ u : Lp ℂ 2 (fockMeasure φ), ∫ z, u z * β z = ⟪b, u⟫_ℂ := by
  set b : ℂ → ℂ := fun z ↦ conj (β z) * (Real.exp (2 * φ z) : ℂ) with hb
  have hm : MemLp b 2 (fockMeasure φ) := by
    rw [memLp_fockMeasure_iff hφ]
    refine Continuous.memLp_of_hasCompactSupport (by fun_prop) ?_
    refine hc.mono fun z hz h0 ↦ hz ?_
    simp [hb, h0]
  refine ⟨hm.toLp b, fun u ↦ ?_⟩
  conv_rhs => rw [← Lp.toLp_coeFn u (Lp.memLp u)]
  rw [inner_toLp_fockMeasure hφ]
  congr 1
  ext z
  have e : (Real.exp (2 * φ z) : ℂ) * (Real.exp (-2 * φ z) : ℂ) = 1 := by
    rw [← ofReal_mul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, ofReal_one]
  rw [hb, map_mul, conj_conj, conj_ofReal]
  linear_combination -(u z * β z) * e

private theorem locallyIntegrable_coeFn (hφ : Continuous φ) (u : Lp ℂ 2 (fockMeasure φ)) :
    LocallyIntegrable u volume := by
  have h := ((memLp_fockMeasure_iff hφ).1 (Lp.memLp u)).locallyIntegrable one_le_two
  have he : Continuous fun z ↦ (Real.exp (φ z) : ℂ) := by fun_prop
  rw [← locallyIntegrableOn_univ]
  refine ((h.locallyIntegrableOn univ).mul_continuousOn he.continuousOn
    isOpen_univ.isLocallyClosed).congr (.of_forall fun z ↦ ?_)
  rw [mul_assoc, ← ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ofReal_one,
    mul_one]

/-- The symbol of a bounded Hankel operator satisfies the assumption of Section 3. -/
theorem IsHankelOperator.isSymbol (hφ : IsDoublingWeight φ μ) (hg : Differentiable ℂ g)
    {T : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ)} (hT : IsHankelOperator φ g T) :
    IsSymbol φ g := by
  refine ⟨hg, fun K hK w ↦ ?_⟩
  obtain ⟨-, h, -, e⟩ := hT K hK w (kernelVec hφ hK w) (coeFn_kernelVec hφ hK w)
  refine ((Lp.memLp (T (kernelVec hφ hK w))).add (Lp.memLp h)).ae_eq ?_
  filter_upwards [e, coeFn_kernelVec hφ hK w] with z a b
  rw [Pi.add_apply, a, b, sub_add_cancel]

/-- `IsHankelValue φ g f u` says that `u = (I - P)(ḡ f)`, where `P` is the orthogonal projection of
`L²(e^{-2φ})` onto `F²_φ`. -/
theorem isHankelValue_iff (hφ : IsDoublingWeight φ μ) {f u : Lp ℂ 2 (fockMeasure φ)}
    (hf : MemLp (fun z ↦ conj (g z) * f z) 2 (fockMeasure φ)) :
    IsHankelValue φ g f u ↔
      haveI := completeSpace_fockSpace hφ
      u = hf.toLp - (fockSpace φ).starProjection hf.toLp := by
  have := completeSpace_fockSpace hφ
  constructor
  · rintro ⟨hu, h, hh, e⟩
    have hd : hf.toLp - u = h := by
      refine Lp.ext ?_
      filter_upwards [e, hf.coeFn_toLp, Lp.coeFn_sub hf.toLp u] with z a b c
      rw [c, Pi.sub_apply, a, b, sub_sub_cancel]
    have hP : (fockSpace φ).starProjection hf.toLp = h := by
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hh fun v hv ↦ ?_
      rw [← hd, sub_sub_cancel]
      exact Submodule.inner_left_of_mem_orthogonal hv hu
    rw [hP, ← hd, sub_sub_cancel]
  · intro hu
    refine ⟨hu ▸ Submodule.sub_starProjection_mem_orthogonal _,
      _, Submodule.starProjection_apply_mem (fockSpace φ) hf.toLp, ?_⟩
    rw [hu]
    filter_upwards [hf.coeFn_toLp,
      Lp.coeFn_sub hf.toLp ((fockSpace φ).starProjection hf.toLp)] with z a b
    rw [b, Pi.sub_apply, a]

/-- The formula **(5)** for every symbol, without boundedness of the operator:
`(ḡ - conj g(w)) k_w = (I - P)(ḡ k_w)`. -/
theorem isHankelValue_normKernel (hφ : IsDoublingWeight φ μ) (hK : IsBergmanKernel φ K)
    (hg : IsSymbol φ g) (w : ℂ) {k u : Lp ℂ 2 (fockMeasure φ)}
    (hk : k =ᵐ[fockMeasure φ] normKernel K w)
    (hu : u =ᵐ[fockMeasure φ] fun z ↦ (conj (g z) - conj (g w)) * normKernel K w z) :
    IsHankelValue φ g k u := by
  have hφc := hφ.continuous
  have hkF : k = (kernelVec hφ hK w : Lp ℂ 2 (fockMeasure φ)) :=
    Lp.ext (hk.trans (coeFn_kernelVec hφ hK w).symm)
  have hv := hg.memLp K hK w
  have huv : u = hv.toLp - conj (g w) • k := by
    refine Lp.ext ?_
    filter_upwards [hu, hk, hv.coeFn_toLp, Lp.coeFn_smul (conj (g w)) k,
      Lp.coeFn_sub hv.toLp (conj (g w) • k)] with z a b c d e
    rw [e, Pi.sub_apply, d, Pi.smul_apply, smul_eq_mul, a, b, c]
    ring
  have horth : ∀ l, ⟪(kernelVec hφ hK l : Lp ℂ 2 (fockMeasure φ)), u⟫_ℂ = 0 := by
    intro l
    have hkw := ((memFock_two_iff hφc).1 (memFock_normKernel hφ hK w).1).2
    have hkl := (memFock_two_iff hφc).1 (memFock_normKernel hφ hK l).1
    have hG : MemLp (fun z ↦ g z * normKernel K l z) 2 (fockMeasure φ) :=
      (hg.memLp K hK l).of_le
        (hg.differentiable.continuous.mul hkl.1.continuous).aestronglyMeasurable
        (.of_forall fun z ↦ by simp)
    set G : fockSpace φ :=
      ⟨hG.toLp _, _, hg.differentiable.mul hkl.1, hG.coeFn_toLp⟩
    have h1 : ⟪hv.toLp, (kernelVec hφ hK l : Lp ℂ 2 (fockMeasure φ))⟫_ℂ =
        ⟪kernelVec hφ hK w, G⟫_ℂ := by
      change ⟪hv.toLp, hkl.2.toLp _⟫_ℂ = ⟪hkw.toLp _, hG.toLp _⟫_ℂ
      rw [inner_toLp_fockMeasure hφc, inner_toLp_fockMeasure hφc]
      congr 1
      ext z
      rw [map_mul, conj_conj]
      ring
    have h2 : ⟪hv.toLp, (kernelVec hφ hK l : Lp ℂ 2 (fockMeasure φ))⟫_ℂ =
        g w * ⟪k, (kernelVec hφ hK l : Lp ℂ 2 (fockMeasure φ))⟫_ℂ := by
      rw [h1, hkF, ← Submodule.coe_inner,
        inner_kernelVec hφ hK w (hg.differentiable.mul hkl.1) hG.coeFn_toLp,
        inner_kernelVec hφ hK w hkl.1 (coeFn_kernelVec hφ hK l), Pi.mul_apply, mul_div_assoc]
    rw [huv, inner_sub_right, inner_smul_right, ← inner_conj_symm _ hv.toLp, h2, map_mul,
      inner_conj_symm, sub_self]
  refine ⟨?_, conj (g w) • k, ?_, ?_⟩
  · have h0 : (innerSL ℂ u).comp (fockSpace φ).subtypeL = 0 := by
      refine ContinuousLinearMap.ext_on (dense_span_kernelVec hφ hK) ?_
      rintro _ ⟨l, rfl⟩
      exact inner_eq_zero_symm.1 (horth l)
    rw [Submodule.mem_orthogonal']
    exact fun v hv' ↦ DFunLike.congr_fun h0 ⟨v, hv'⟩
  · exact Submodule.smul_mem _ _ (hkF ▸ (kernelVec hφ hK w).property)
  · filter_upwards [hu, hk, Lp.coeFn_smul (conj (g w)) k] with z a b c
    rw [a, c, Pi.smul_apply, smul_eq_mul, b]
    ring

/-- The formula **(5)** for a bounded extension `T`: `T k_λ(z) = (conj g(z) - conj g(λ)) k_λ(z)`. -/
theorem IsHankelOperator.apply_normKernel (hφ : IsDoublingWeight φ μ) (hK : IsBergmanKernel φ K)
    (hg : Differentiable ℂ g) {T : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ)}
    (hT : IsHankelOperator φ g T) (w : ℂ) {k : fockSpace φ}
    (hk : (k : Lp ℂ 2 (fockMeasure φ)) =ᵐ[fockMeasure φ] normKernel K w) :
    T k =ᵐ[fockMeasure φ] fun z ↦ (conj (g z) - conj (g w)) * normKernel K w z := by
  have hs := hT.isSymbol hφ hg
  have hm : MemLp (fun z ↦ (conj (g z) - conj (g w)) * normKernel K w z) 2 (fockMeasure φ) := by
    have h := (hs.memLp K hK w).sub
      ((((memFock_two_iff hφ.continuous).1 (memFock_normKernel hφ hK w).1).2).const_mul
        (conj (g w)))
    simpa only [sub_mul, Pi.sub_def] using h
  have h := (hT K hK w k hk).eq
    (isHankelValue_normKernel hφ hK hs w hk hm.coeFn_toLp)
  rw [h]
  exact hm.coeFn_toLp

/-- The extension of the Hankel operator to a bounded operator is unique. -/
theorem IsHankelOperator.unique (hφ : IsDoublingWeight φ μ) (hg : Differentiable ℂ g)
    {T T' : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ)} (hT : IsHankelOperator φ g T)
    (hT' : IsHankelOperator φ g T') : T = T' := by
  obtain ⟨K, hK, -⟩ := existsUnique_isBergmanKernel hφ.continuous
  refine ContinuousLinearMap.ext_on (dense_span_kernelVec hφ hK) ?_
  rintro _ ⟨w, rfl⟩
  exact Lp.ext ((hT.apply_normKernel hφ hK hg w (coeFn_kernelVec hφ hK w)).trans
    (hT'.apply_normKernel hφ hK hg w (coeFn_kernelVec hφ hK w)).symm)

/-- **The formula (4)**, for one function and without boundedness of the operators: if `f ∈ F²_φ`
and `ḡ f ∈ L²(e^{-2φ})`, then `(I - P)(ḡ f)` is the canonical solution of `∂̄u = conj(g') f`. For
`g(z) = z` this is `N f = (I - P)(z̄ f)`. -/
theorem isCanonicalSolution_iff_isHankelValue (hφ : IsDoublingWeight φ μ)
    (hg : Differentiable ℂ g) (f : fockSpace φ)
    (hf : MemLp (fun z ↦ conj (g z) * (f : Lp ℂ 2 (fockMeasure φ)) z) 2 (fockMeasure φ))
    (u : Lp ℂ 2 (fockMeasure φ)) :
    IsCanonicalSolution φ (fun z ↦ conj (deriv g z) * (f : Lp ℂ 2 (fockMeasure φ)) z) u ↔
      IsHankelValue φ g f u := by
  have hφc := hφ.continuous
  obtain ⟨κ, hκ, hfκ⟩ := f.property
  have hfκ' := ae_volume hφc hfκ
  have hsol : IsWeakDbarSol univ (fun z ↦ conj (g z) * (f : Lp ℂ 2 (fockMeasure φ)) z)
      (fun z ↦ conj (deriv g z) * (f : Lp ℂ 2 (fockMeasure φ)) z) := by
    refine (isWeakDbarSol_conj_mul hg hκ).congr_ae ?_ ?_ <;>
    · rw [Measure.restrict_univ]
      filter_upwards [hfκ'] with z hz
      rw [hz]
  rw [isCanonicalSolution_coeFn_iff hφc]
  constructor
  · rintro ⟨hu, horth⟩
    have h0 := hu.sub hsol
    rw [sub_self] at h0
    obtain ⟨H, hH, he⟩ := h0.exists_differentiableOn_ae_eq isOpen_univ
    rw [Measure.restrict_univ] at he
    refine ⟨horth, hf.toLp - u, ⟨-H, (differentiableOn_univ.1 hH).neg, ?_⟩, ?_⟩
    · filter_upwards [hf.coeFn_toLp, Lp.coeFn_sub hf.toLp u,
        (fockMeasure_absolutelyContinuous φ).ae_eq he] with z a b c
      rw [b, Pi.sub_apply, a, Pi.neg_apply, ← c, Pi.sub_apply, neg_sub]
    · filter_upwards [hf.coeFn_toLp, Lp.coeFn_sub hf.toLp u] with z a b
      rw [b, Pi.sub_apply, a, sub_sub_cancel]
  · rintro ⟨horth, k, ⟨H, hH, hkH⟩, e⟩
    refine ⟨?_, horth⟩
    have h0 := hsol.sub (hH.differentiableOn.isWeakDbarSol_zero isOpen_univ)
    rw [sub_zero] at h0
    refine h0.congr_ae ?_ .rfl
    rw [Measure.restrict_univ]
    filter_upwards [ae_volume hφc e, ae_volume hφc hkH] with z a b
    rw [a, Pi.sub_apply, b]

/-- The remark after (4): `z̄ f ∈ L²(e^{-2φ})` does not hold for all `f ∈ F²_φ`. -/
theorem exists_not_memLp_conj_mul (hφ : IsDoublingWeight φ μ) :
    ∃ f : fockSpace φ,
      ¬ MemLp (fun z ↦ conj z * (f : Lp ℂ 2 (fockMeasure φ)) z) 2 (fockMeasure φ) := by
  have := completeSpace_fockSpace hφ
  obtain ⟨K, hK, -⟩ := existsUnique_isBergmanKernel hφ.continuous
  by_contra! hall
  have hm : ∀ f : fockSpace φ,
      MemLp (fun z ↦ z * (f : Lp ℂ 2 (fockMeasure φ)) z) 2 (fockMeasure φ) := fun f ↦
    (hall f).of_le
      (continuous_id.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))
      (.of_forall fun z ↦ by simp)
  have hmem : ∀ f : fockSpace φ, (hm f).toLp _ ∈ fockSpace φ := by
    intro f
    obtain ⟨h, hh, hfh⟩ := f.property
    refine ⟨fun z ↦ z * h z, differentiable_id.mul hh, (hm f).coeFn_toLp.trans ?_⟩
    filter_upwards [hfh] with z hz
    rw [hz]
  let M : fockSpace φ →ₗ[ℂ] fockSpace φ :=
    { toFun := fun f ↦ ⟨(hm f).toLp _, hmem f⟩
      map_add' := fun a b ↦ by
        refine Subtype.ext (Lp.ext ?_)
        filter_upwards [(hm (a + b)).coeFn_toLp, (hm a).coeFn_toLp, (hm b).coeFn_toLp,
          Lp.coeFn_add ((hm a).toLp _) ((hm b).toLp _),
          Lp.coeFn_add (a : Lp ℂ 2 (fockMeasure φ)) b] with z h1 h2 h3 h4 h5
        simp only [Submodule.coe_add] at h1 ⊢
        rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, mul_add]
      map_smul' := fun c a ↦ by
        refine Subtype.ext (Lp.ext ?_)
        filter_upwards [(hm (c • a)).coeFn_toLp, (hm a).coeFn_toLp,
          Lp.coeFn_smul c ((hm a).toLp _),
          Lp.coeFn_smul c (a : Lp ℂ 2 (fockMeasure φ))] with z h1 h2 h3 h4
        simp only [SetLike.val_smul, RingHom.id_apply] at h1 ⊢
        rw [h1, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          mul_left_comm] }
  have hM : ∀ (w : ℂ) (f : fockSpace φ),
      ⟪kernelVec hφ hK w, M f⟫_ℂ = w * ⟪kernelVec hφ hK w, f⟫_ℂ := by
    intro w f
    obtain ⟨h, hh, hfh⟩ := f.property
    have hMf : (M f : Lp ℂ 2 (fockMeasure φ)) =ᵐ[fockMeasure φ] fun z ↦ z * h z := by
      refine (hm f).coeFn_toLp.trans ?_
      filter_upwards [hfh] with z hz
      rw [hz]
    rw [inner_kernelVec hφ hK w (differentiable_id.fun_mul hh) hMf,
      inner_kernelVec hφ hK w hh hfh, mul_div_assoc]
  have hcont : Continuous M := by
    refine M.continuous_of_seq_closed_graph fun a x y ha hy ↦ ?_
    have h0 : y - M x ∈ (Submodule.span ℂ (range (kernelVec hφ hK)))ᗮ := by
      have hz : ∀ w, ⟪kernelVec hφ hK w, y - M x⟫_ℂ = 0 := by
        intro w
        have h1 : Tendsto (fun n ↦ ⟪kernelVec hφ hK w, M (a n)⟫_ℂ) atTop
            (𝓝 ⟪kernelVec hφ hK w, y⟫_ℂ) := tendsto_const_nhds.inner hy
        have h2 : Tendsto (fun n ↦ ⟪kernelVec hφ hK w, M (a n)⟫_ℂ) atTop
            (𝓝 (w * ⟪kernelVec hφ hK w, x⟫_ℂ)) := by
          simp only [hM]
          exact (tendsto_const_nhds.inner ha).const_mul w
        rw [inner_sub_right, hM, tendsto_nhds_unique h1 h2, sub_self]
      rw [Submodule.mem_orthogonal]
      intro v hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨w, rfl⟩ := hv
        exact hz w
      | zero => exact inner_zero_left _
      | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
      | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
    rw [Submodule.topologicalClosure_eq_top_iff.1
      (Submodule.dense_iff_topologicalClosure_eq_top.1 (dense_span_kernelVec hφ hK)),
      Submodule.mem_bot, sub_eq_zero] at h0
    exact h0
  set L : fockSpace φ →L[ℂ] fockSpace φ := ⟨M, hcont⟩
  set w : ℂ := ((‖L‖ + 1 : ℝ) : ℂ) with hw
  have h1 : ⟪kernelVec hφ hK w, L (kernelVec hφ hK w)⟫_ℂ = w := by
    change ⟪kernelVec hφ hK w, M (kernelVec hφ hK w)⟫_ℂ = w
    rw [hM, inner_self_eq_norm_sq_to_K, norm_kernelVec]
    simp
  have h2 := norm_inner_le_norm (𝕜 := ℂ) (kernelVec hφ hK w) (L (kernelVec hφ hK w))
  have h3 := L.le_opNorm (kernelVec hφ hK w)
  rw [h1, norm_kernelVec, one_mul] at h2
  rw [norm_kernelVec, mul_one] at h3
  have h4 : ‖w‖ = ‖L‖ + 1 := by
    rw [hw, norm_real, Real.norm_of_nonneg (by positivity)]
  linarith

/-- Let `g` be a symbol. A bounded operator `T` on `F²_φ` extends the Hankel operator with symbol
`ḡ` if and only if, for all `f ∈ F²_φ`, `T f` is the solution of `∂̄u = conj(g') f` of minimal norm
in `L²(e^{-2φ})`. -/
theorem isHankelOperator_iff_isCanonicalSolution (hφ : IsDoublingWeight φ μ)
    (hg : IsSymbol φ g) (T : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ)) :
    IsHankelOperator φ g T ↔
      ∀ f : fockSpace φ, IsCanonicalSolution φ (fun z ↦ conj (deriv g z) *
        (f : Lp ℂ 2 (fockMeasure φ)) z) (T f) := by
  have hφc := hφ.continuous
  have hgd := hg.differentiable
  constructor
  · intro hT f
    obtain ⟨K, hK, -⟩ := existsUnique_isBergmanKernel hφc
    have hker : ∀ w, IsCanonicalSolution φ (fun z ↦ conj (deriv g z) *
        (kernelVec hφ hK w : Lp ℂ 2 (fockMeasure φ)) z) (T (kernelVec hφ hK w)) := by
      intro w
      have hm : MemLp (fun z ↦ conj (g z) * (kernelVec hφ hK w : Lp ℂ 2 (fockMeasure φ)) z) 2
          (fockMeasure φ) := by
        refine (hg.memLp K hK w).ae_eq ?_
        filter_upwards [coeFn_kernelVec hφ hK w] with z hz
        rw [hz]
      exact (isCanonicalSolution_iff_isHankelValue hφ hgd _ hm _).2
        (hT K hK w _ (coeFn_kernelVec hφ hK w))
    rw [isCanonicalSolution_coeFn_iff hφc]
    have hg' : Continuous fun z ↦ conj (deriv g z) :=
      continuous_conj.comp hgd.deriv.continuous
    have hdata : LocallyIntegrableOn
        (fun z ↦ conj (deriv g z) * (f : Lp ℂ 2 (fockMeasure φ)) z) univ volume :=
      ((locallyIntegrable_coeFn hφc (f : Lp ℂ 2 (fockMeasure φ))).locallyIntegrableOn
        univ).continuousOn_mul hg'.continuousOn isOpen_univ.isLocallyClosed
    refine ⟨⟨(locallyIntegrable_coeFn hφc (T f)).locallyIntegrableOn _, hdata,
      fun α hα hc hs ↦ ?_⟩, ?_⟩
    · have hα1 : ContDiff ℝ 1 α := hα.of_le (by exact_mod_cast le_top)
      obtain ⟨b₁, h₁⟩ := exists_inner_eq_integral_mul hφc (continuous_dbar hα1)
        (hasCompactSupport_dbar hc)
      obtain ⟨b₂, h₂⟩ := exists_inner_eq_integral_mul (β := fun z ↦ conj (deriv g z) * α z) hφc
        (hg'.mul hα.continuous) hc.mul_left
      have hrhs : ∀ v : Lp ℂ 2 (fockMeasure φ),
          ∫ z, conj (deriv g z) * v z * α z = ⟪b₂, v⟫_ℂ := by
        intro v
        rw [← h₂]
        congr 1
        ext z
        ring
      have h0 : (innerSL ℂ b₁).comp T + (innerSL ℂ b₂).comp (fockSpace φ).subtypeL = 0 := by
        refine ContinuousLinearMap.ext_on (dense_span_kernelVec hφ hK) ?_
        rintro _ ⟨w, rfl⟩
        change ⟪b₁, T (kernelVec hφ hK w)⟫_ℂ +
          ⟪b₂, (kernelVec hφ hK w : Lp ℂ 2 (fockMeasure φ))⟫_ℂ = 0
        rw [← h₁, ← hrhs, (hker w).isWeakDbarSol.2.2 α hα hc hs, neg_add_cancel]
      rw [h₁, hrhs]
      exact eq_neg_of_add_eq_zero_left (DFunLike.congr_fun h0 f)
    · rw [Submodule.mem_orthogonal]
      intro v hv
      have h0 : (innerSL ℂ v).comp T = 0 := by
        refine ContinuousLinearMap.ext_on (dense_span_kernelVec hφ hK) ?_
        rintro _ ⟨w, rfl⟩
        exact Submodule.inner_right_of_mem_orthogonal hv
          ((isCanonicalSolution_coeFn_iff hφc _).1 (hker w)).2
      exact DFunLike.congr_fun h0 f
  · intro H K hK w k hk
    refine (isCanonicalSolution_iff_isHankelValue hφ hgd k ?_ _).1 (H k)
    refine (hg.memLp K hK w).ae_eq ?_
    filter_upwards [hk] with z hz
    rw [hz]

/-- **The observation (4)** at the beginning of Section 3: on `F²_φ` the canonical solution operator
is the Hankel operator with symbol `z̄`. -/
theorem isHankelOperator_id_iff (hφ : IsDoublingWeight φ μ)
    (T : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ)) :
    IsHankelOperator φ (fun z ↦ z) T ↔
      ∀ f : fockSpace φ, IsCanonicalSolution φ (f : Lp ℂ 2 (fockMeasure φ)) (T f) := by
  have hs : IsSymbol φ fun z ↦ z := by
    simpa using isSymbol_polynomial hφ Polynomial.X
  rw [isHankelOperator_iff_isCanonicalSolution hφ hs]
  simp

/-- The bounded extension satisfies `T f = (I - P)(ḡ f)` for every `f ∈ F²_φ` with
`ḡ f ∈ L²(e^{-2φ})`, not only on the span of the kernels. -/
theorem IsHankelOperator.isHankelValue (hφ : IsDoublingWeight φ μ) (hg : Differentiable ℂ g)
    {T : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ)} (hT : IsHankelOperator φ g T) (f : fockSpace φ)
    (hf : MemLp (fun z ↦ conj (g z) * (f : Lp ℂ 2 (fockMeasure φ)) z) 2 (fockMeasure φ)) :
    IsHankelValue φ g f (T f) := by
  exact (isCanonicalSolution_iff_isHankelValue hφ hg f hf _).1
    ((isHankelOperator_iff_isCanonicalSolution hφ (hT.isSymbol hφ hg) T).1 hT f)

end FockHankel
