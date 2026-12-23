/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHankel.Schatten
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.HilbertSchmidt
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.HilbertSchmidt

/-!
# Integral operators in Schatten classes (Theorem 7)

Theorem 7 of O. Constantin and J. Ortega-Cerdà, *Some spectral properties of the canonical solution
operator to `∂̄` on weighted Fock spaces*, J. Math. Anal. Appl. **377** (2011), 353–361. It is a
theorem of B. Russo, *On the Hausdorff–Young theorem for integral operators*, Pacific J. Math.
**68** (1977): if `p ≥ 2` and the kernel `G` and its adjoint are in `L^p(L^{p'})`, then the integral
operator with kernel `G` is in `S^p`.

The paper quotes it. The proof here (`exists_integralOperator_tsum_singularValue_rpow_le`, for a
kernel on a product `X × Y`) cuts the kernel, for every `t > 0`, at a height that depends on the
point: Schur's test bounds the norm of one part by `t`, and the Hilbert–Schmidt norm controls the
other part. Counting the singular numbers, the layer cake formula and Tonelli's theorem then give
`∑ σ_n^p ≤ C (‖G‖^p + ‖G*‖^p)` with `C` depending only on `p`. The case `p = 2` is the
Hilbert–Schmidt one.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

@[expose] public noncomputable section

namespace FockHankel

variable {X Y 𝕜 : Type*} [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜]

/-- `T` is the integral operator with kernel `G`, from `L²(ν)` to `L²(μ)`, with absolutely
convergent integrals. -/
private def IsIntegralOperator (μ : Measure X) (ν : Measure Y) (G : X → Y → 𝕜)
    (T : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) : Prop :=
  ∀ f : Lp 𝕜 2 ν, (∀ᵐ x ∂μ, Integrable (fun y ↦ G x y * f y) ν) ∧
    T f =ᵐ[μ] fun x ↦ ∫ y, G x y * f y ∂ν

/-- Step 3: a kernel determines its integral operator. -/
private theorem IsIntegralOperator.unique {μ : Measure X} {ν : Measure Y} {G : X → Y → 𝕜}
    {S T : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ} (hS : IsIntegralOperator μ ν G S)
    (hT : IsIntegralOperator μ ν G T) : S = T :=
  ContinuousLinearMap.ext fun f ↦ Lp.ext ((hS f).2.trans (hT f).2.symm)

/-- Step 3: the sum of two integral operators has the sum of the kernels. -/
private theorem IsIntegralOperator.add {μ : Measure X} {ν : Measure Y} {G G₁ G₂ : X → Y → 𝕜}
    {T₁ T₂ : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ} (h₂ : IsIntegralOperator μ ν G₂ T₂)
    (h₁ : IsIntegralOperator μ ν G₁ T₁) (h : ∀ x y, G x y = G₂ x y + G₁ x y) :
    IsIntegralOperator μ ν G (T₂ + T₁) := by
  intro f
  refine ⟨?_, ?_⟩
  · filter_upwards [(h₂ f).1, (h₁ f).1] with x i₂ i₁
    exact (i₂.add i₁).congr (ae_of_all _ fun y ↦ by simp [h, add_mul])
  · filter_upwards [(h₂ f).1, (h₁ f).1, (h₂ f).2, (h₁ f).2, Lp.coeFn_add (T₂ f) (T₁ f)]
      with x i₂ i₁ e₂ e₁ e
    refine e.trans ?_
    rw [Pi.add_apply, e₂, e₁, ← integral_add i₂ i₁]
    simp [h, add_mul]

/-- Step 0: replacing the kernel by an a.e. equal one does not change the operator. -/
private theorem IsIntegralOperator.congr_ae {μ : Measure X} {ν : Measure Y} [SFinite ν]
    {G G' : X → Y → 𝕜} {T : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ} (hT : IsIntegralOperator μ ν G T)
    (h : Function.uncurry G =ᵐ[μ.prod ν] Function.uncurry G') :
    IsIntegralOperator μ ν G' T := by
  intro f
  have h' : ∀ᵐ x ∂μ, (fun y ↦ G x y * f y) =ᵐ[ν] fun y ↦ G' x y * f y := by
    filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
    filter_upwards [hx] with y hy
    simp only [Function.uncurry] at hy
    rw [hy]
  refine ⟨?_, (hT f).2.trans ?_⟩
  · filter_upwards [(hT f).1, h'] with x hx h''
    exact hx.congr h''
  · filter_upwards [h'] with x h''
    exact integral_congr_ae h''

/-- Step 0: the mixed norm does not change if the kernel is changed on a null set. -/
private theorem mixedNormPow_congr_ae {p q : ℝ} {μ : Measure X} {ν : Measure Y} [SFinite ν]
    {G G' : X → Y → ℂ} (h : Function.uncurry G =ᵐ[μ.prod ν] Function.uncurry G') :
    mixedNormPow μ ν p q G = mixedNormPow μ ν p q G' := by
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [hx] with y hy
  simp only [Function.uncurry] at hy
  rw [hy]

/-- Step 0: the same for the mixed norm of the adjoint kernel. -/
private theorem mixedNormPow_adjoint_congr_ae {p q : ℝ} {μ : Measure X} {ν : Measure Y}
    [SFinite μ] [SFinite ν] {G G' : X → Y → ℂ}
    (h : Function.uncurry G =ᵐ[μ.prod ν] Function.uncurry G') :
    mixedNormPow ν μ p q (fun y x ↦ conj (G x y)) =
      mixedNormPow ν μ p q fun y x ↦ conj (G' x y) := by
  refine mixedNormPow_congr_ae ?_
  filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae h] with z hz
  exact congrArg conj hz

/-- Step 1 (Schur part), one row: if `∫ g^q ≤ t g(y)^(q-1)` for `y ∈ S`, then `∫_S g ≤ t`. -/
private theorem lintegral_indicator_le_of_lintegral_rpow_le {ν : Measure Y} {g : Y → ℝ≥0∞}
    (hg : AEMeasurable g ν) (hfin : ∀ y, g y ≠ ∞) {q : ℝ} (hq : 1 < q) {t : ℝ≥0∞} (ht : t ≠ ∞)
    {S : Set Y} (hSm : MeasurableSet S) (hS : ∀ y ∈ S, ∫⁻ z, g z ^ q ∂ν ≤ t * g y ^ (q - 1)) :
    ∫⁻ y, S.indicator g y ∂ν ≤ t := by
  set a := ∫⁻ z, g z ^ q ∂ν with ha
  have h1 (y : Y) : a * S.indicator g y ≤ t * g y ^ q := by
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy]
      calc a * g y ≤ t * g y ^ (q - 1) * g y := by gcongr; exact hS y hy
        _ = t * g y ^ q := by
          rw [mul_assoc]; congr 1
          conv_lhs => rw [← ENNReal.rpow_one (g y), ← ENNReal.rpow_mul, one_mul]
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one]; ring_nf
    · simp [hy]
  rcases eq_or_ne a 0 with h0 | h0
  · rw [ha, lintegral_eq_zero_iff' (by fun_prop)] at h0
    refine le_of_eq_of_le ((lintegral_eq_zero_iff' (hg.indicator hSm)).2 ?_) zero_le
    filter_upwards [h0] with y hy
    have : g y = 0 :=
      (by simpa [ENNReal.rpow_eq_zero_iff, show ¬ q < 0 by linarith] using hy :
        g y = 0 ∧ 0 < q).1
    by_cases hy : y ∈ S <;> simp [hy, this]
  rcases eq_or_ne a ∞ with hi | hi
  · have : S = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy ↦ ?_
      have := hS y hy
      rw [hi, top_le_iff] at this
      exact ENNReal.mul_ne_top ht (ENNReal.rpow_ne_top_of_nonneg (by linarith) (hfin y)) this
    simp [this]
  have h2 : a * ∫⁻ y, S.indicator g y ∂ν ≤ a * t := by
    rw [← lintegral_const_mul' _ _ hi, mul_comm a t, ha, ← lintegral_const_mul' _ _ ht]
    exact lintegral_mono h1
  exact (ENNReal.mul_le_mul_iff_right h0 hi).1 h2

/-- The set of step 1 on which the kernel is cut off at height `t`: the pairs `(x, y)` where `a(x)`
and `b(y)` are at most `t |G(x, y)|^(q-1)`. -/
private def lowSet (μ : Measure X) (ν : Measure Y) (q : ℝ) (G : X → Y → 𝕜) (t : ℝ) :
    Set (X × Y) :=
  {z | ∫⁻ y, ‖G z.1 y‖ₑ ^ q ∂ν ≤ ENNReal.ofReal t * ‖G z.1 z.2‖ₑ ^ (q - 1) ∧
    ∫⁻ x, ‖G x z.2‖ₑ ^ q ∂μ ≤ ENNReal.ofReal t * ‖G z.1 z.2‖ₑ ^ (q - 1)}

/-- Step 1: the set `lowSet` is measurable. -/
private theorem measurableSet_lowSet (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (q : ℝ) {G : X → Y → 𝕜} (hG : Measurable (Function.uncurry G)) (t : ℝ) :
    MeasurableSet (lowSet μ ν q G t) := by
  have hg : Measurable fun z : X × Y ↦ ‖G z.1 z.2‖ₑ := hG.eNorm
  have ha : Measurable fun x ↦ ∫⁻ y, ‖G x y‖ₑ ^ q ∂ν := (hg.pow_const q).lintegral_prod_right'
  have hb : Measurable fun y ↦ ∫⁻ x, ‖G x y‖ₑ ^ q ∂μ := (hg.pow_const q).lintegral_prod_left'
  exact (measurableSet_le (ha.comp measurable_fst) (by fun_prop)).inter
    (measurableSet_le (hb.comp measurable_snd) (by fun_prop))

/-- Step 1 (Schur's test): a kernel whose row and column integrals are at most `t` defines an
operator of norm at most `t`. -/
private theorem exists_isIntegralOperator_norm_le {μ : Measure X} {ν : Measure Y} [SFinite μ]
    [SFinite ν] {G : X → Y → 𝕜} (hG : AEStronglyMeasurable (Function.uncurry G) (μ.prod ν))
    {t : ℝ≥0} (hA : ∀ x, ∫⁻ y, ‖G x y‖ₑ ∂ν ≤ t) (hB : ∀ y, ∫⁻ x, ‖G x y‖ₑ ∂μ ≤ t) :
    ∃ T : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ, IsIntegralOperator μ ν G T ∧ ‖T‖ ≤ t := by
  have hn (z : 𝕜) : ‖ContinuousLinearMap.mul 𝕜 𝕜 z‖ₑ = ‖z‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]; simp
  let K : X → Y → 𝕜 →L[𝕜] 𝕜 := fun x y ↦ ContinuousLinearMap.mul 𝕜 𝕜 (G x y)
  have hK : AEStronglyMeasurable (Function.uncurry K) (μ.prod ν) :=
    (ContinuousLinearMap.mul 𝕜 𝕜).continuous.comp_aestronglyMeasurable hG
  have k1 : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂ν ≤ (t : ℝ≥0∞) :=
    ae_of_all _ fun x ↦ by simpa only [K, hn] using hA x
  have k2 : ∀ᵐ y ∂ν, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ (t : ℝ≥0∞) :=
    ae_of_all _ fun y ↦ by simpa only [K, hn] using hB y
  refine ⟨TauCeti.integralOperatorLp K 2 hK k1 k2, fun f ↦
    ⟨TauCeti.ae_integrable_apply_of_memLp hK (Lp.memLp f) one_le_two k1 k2,
      TauCeti.coeFn_integralOperatorLp f⟩, ?_⟩
  refine TauCeti.norm_integralOperatorLp_le_max.trans ?_
  simp

/-- Step 1: the part of the kernel on `lowSet` is an operator of norm at most `t`. -/
private theorem exists_isIntegralOperator_lowSet (μ : Measure X) (ν : Measure Y) [SFinite μ]
    [SFinite ν] {q : ℝ} (hq : 1 < q) {G : X → Y → 𝕜}
    (hG : Measurable (Function.uncurry G)) {t : ℝ} (ht : 0 < t) :
    ∃ T : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ, IsIntegralOperator μ ν
      (fun x y ↦ (lowSet μ ν q G t).indicator (Function.uncurry G) (x, y)) T ∧ ‖T‖ ≤ t := by
  have hS := measurableSet_lowSet μ ν q hG t
  have r1 (x) : ∫⁻ y, ‖(lowSet μ ν q G t).indicator (Function.uncurry G) (x, y)‖ₑ ∂ν ≤
      (t.toNNReal : ℝ≥0∞) := by
    have := lintegral_indicator_le_of_lintegral_rpow_le (ν := ν) (g := fun y ↦ ‖G x y‖ₑ)
      (by fun_prop)
      (fun _ ↦ eNorm_ne_top) hq (t := ENNReal.ofReal t) ENNReal.ofReal_ne_top
      (S := {y | (x, y) ∈ lowSet μ ν q G t}) (hS.preimage (by fun_prop)) (fun y hy ↦ hy.1)
    refine le_of_eq_of_le (lintegral_congr fun y ↦ ?_) this
    by_cases h : (x, y) ∈ lowSet μ ν q G t <;> simp [h, indicator]
  have r2 (y) : ∫⁻ x, ‖(lowSet μ ν q G t).indicator (Function.uncurry G) (x, y)‖ₑ ∂μ ≤
      (t.toNNReal : ℝ≥0∞) := by
    have := lintegral_indicator_le_of_lintegral_rpow_le (ν := μ) (g := fun x ↦ ‖G x y‖ₑ)
      (by fun_prop)
      (fun _ ↦ eNorm_ne_top) hq (t := ENNReal.ofReal t) ENNReal.ofReal_ne_top
      (S := {x | (x, y) ∈ lowSet μ ν q G t}) (hS.preimage (by fun_prop)) (fun x hx ↦ hx.2)
    refine le_of_eq_of_le (lintegral_congr fun x ↦ ?_) this
    by_cases h : (x, y) ∈ lowSet μ ν q G t <;> simp [h, indicator]
  obtain ⟨T, hT, hn⟩ := exists_isIntegralOperator_norm_le (μ := μ) (ν := ν)
    (G := fun x y ↦ (lowSet μ ν q G t).indicator (Function.uncurry G) (x, y))
    (hG.indicator hS).aestronglyMeasurable r1 r2
  exact ⟨T, hT, hn.trans (by simp [ht.le])⟩

/-- Step 2 (Hilbert–Schmidt part): a square integrable kernel defines an operator whose singular
numbers satisfy `∑ σ_n² = ‖G‖₂²`. -/
private theorem exists_isIntegralOperator_tsum_sq_eq {μ : Measure X} {ν : Measure Y}
    [SigmaFinite μ] [SigmaFinite ν] {G : X → Y → 𝕜}
    (hG : AEStronglyMeasurable (Function.uncurry G) (μ.prod ν))
    (h : ∫⁻ z, ‖G z.1 z.2‖ₑ ^ (2 : ℝ) ∂(μ.prod ν) < ∞) :
    ∃ T : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ, IsIntegralOperator μ ν G T ∧
      ∑' n, (T.singularValue n : ℝ≥0∞) ^ 2 = ∫⁻ z, ‖G z.1 z.2‖ₑ ^ (2 : ℝ) ∂(μ.prod ν) := by
  have hE : eLpNorm (Function.uncurry G) 2 (μ.prod ν) ^ (2 : ℝ) =
      ∫⁻ z, ‖G z.1 z.2‖ₑ ^ (2 : ℝ) ∂(μ.prod ν) := by
    simpa [Function.uncurry] using eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hG
  have hL : MemLp (Function.uncurry G) 2 (μ.prod ν) := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
    refine lt_top_iff_ne_top.2 fun htop ↦ ?_
    rw [htop, ENNReal.top_rpow_of_pos two_pos] at hE
    exact h.ne hE.symm
  obtain ⟨_, e, -⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 ν)
  refine ⟨TauCeti.integralOperatorL2 μ ν hL.toLp, fun f ↦
    ⟨TauCeti.ae_integrable_kernel_mul hL (Lp.memLp f), ?_⟩, ?_⟩
  · filter_upwards [TauCeti.coeFn_integralOperatorL2 hL.toLp f,
      Measure.ae_ae_of_ae_prod hL.coeFn_toLp] with x h1 h2
    rw [h1]
    exact integral_congr_ae (by filter_upwards [h2] with y hy; rw [hy]; rfl)
  · rw [ContinuousLinearMap.tsum_singularValue_sq_eq_hilbertSchmidtEnergy _ e,
      TauCeti.hilbertSchmidtEnergy_integralOperatorL2, ← hE, Lp.eNorm_toLp,
      ← ENNReal.rpow_natCast]
    norm_num

/-- The bound of step 2 for one of the two majorants `w` (that is, `a(x)` or `b(y)`): the integral
of `g²` over the set where `t g^(q-1) < w`. -/
private def tailSq {Z : Type*} [MeasurableSpace Z] (m : Measure Z) (q : ℝ) (g w : Z → ℝ≥0∞)
    (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, (if ENNReal.ofReal t * g z ^ (q - 1) < w z then g z ^ (2 : ℝ) else 0) ∂m

/-- Step 2: the `L²` norm of the part of the kernel off `lowSet` is bounded by the two tails. -/
private theorem lintegral_compl_lowSet_le (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (q : ℝ) {G : X → Y → 𝕜} (hG : Measurable (Function.uncurry G)) (t : ℝ) :
    ∫⁻ z, ‖(lowSet μ ν q G t)ᶜ.indicator (Function.uncurry G) z‖ₑ ^ (2 : ℝ) ∂(μ.prod ν) ≤
      tailSq (μ.prod ν) q (fun z ↦ ‖G z.1 z.2‖ₑ) (fun z ↦ ∫⁻ y, ‖G z.1 y‖ₑ ^ q ∂ν) t +
      tailSq (μ.prod ν) q (fun z ↦ ‖G z.1 z.2‖ₑ) (fun z ↦ ∫⁻ x, ‖G x z.2‖ₑ ^ q ∂μ) t := by
  have hg : Measurable fun z : X × Y ↦ ‖G z.1 z.2‖ₑ := hG.eNorm
  have ha : Measurable fun x ↦ ∫⁻ y, ‖G x y‖ₑ ^ q ∂ν := (hg.pow_const q).lintegral_prod_right'
  have hm : Measurable fun z : X × Y ↦
      (if ENNReal.ofReal t * ‖G z.1 z.2‖ₑ ^ (q - 1) < ∫⁻ y, ‖G z.1 y‖ₑ ^ q ∂ν
        then ‖G z.1 z.2‖ₑ ^ (2 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt (by fun_prop) (ha.comp measurable_fst)) (by fun_prop)
      measurable_const
  unfold tailSq
  rw [← lintegral_add_left hm]
  refine lintegral_mono fun z ↦ ?_
  by_cases h : z ∈ lowSet μ ν q G t
  · simp [h]
  · rcases not_and_or.1 h with h' | h' <;> rw [not_le] at h' <;> simp [h, h', Function.uncurry]

/-- Steps 1 and 2, the decomposition at height `t`: the integral operator is the sum of an operator
of norm at most `t` and one whose `∑ σ_n²` is bounded by the two tails. -/
private theorem exists_decomposition_at_height (μ : Measure X) (ν : Measure Y) [SigmaFinite μ]
    [SigmaFinite ν] {q : ℝ} (hq : 1 < q) {G : X → Y → 𝕜}
    (hG : Measurable (Function.uncurry G)) {t : ℝ} (ht : 0 < t)
    (hfin : tailSq (μ.prod ν) q (fun z ↦ ‖G z.1 z.2‖ₑ) (fun z ↦ ∫⁻ y, ‖G z.1 y‖ₑ ^ q ∂ν) t +
      tailSq (μ.prod ν) q (fun z ↦ ‖G z.1 z.2‖ₑ) (fun z ↦ ∫⁻ x, ‖G x z.2‖ₑ ^ q ∂μ) t < ∞) :
    ∃ T₁ T₂ : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ, IsIntegralOperator μ ν G (T₂ + T₁) ∧ ‖T₁‖ ≤ t ∧
      ∑' n, (T₂.singularValue n : ℝ≥0∞) ^ 2 ≤
        tailSq (μ.prod ν) q (fun z ↦ ‖G z.1 z.2‖ₑ) (fun z ↦ ∫⁻ y, ‖G z.1 y‖ₑ ^ q ∂ν) t +
        tailSq (μ.prod ν) q (fun z ↦ ‖G z.1 z.2‖ₑ) (fun z ↦ ∫⁻ x, ‖G x z.2‖ₑ ^ q ∂μ) t := by
  have hsq := lintegral_compl_lowSet_le μ ν q hG t
  obtain ⟨T₁, h₁, hn⟩ := exists_isIntegralOperator_lowSet μ ν hq hG ht
  obtain ⟨T₂, h₂, hHS⟩ := exists_isIntegralOperator_tsum_sq_eq (μ := μ) (ν := ν)
    (G := fun x y ↦ (lowSet μ ν q G t)ᶜ.indicator (Function.uncurry G) (x, y))
    (hG.indicator (measurableSet_lowSet μ ν q hG t).compl).aestronglyMeasurable
    (hsq.trans_lt hfin)
  refine ⟨T₁, T₂, h₂.add h₁ fun x y ↦ ?_, hn, hHS.le.trans hsq⟩
  exact (indicator_compl_add_self_apply (lowSet μ ν q G t) (Function.uncurry G) (x, y)).symm

/-- For Hölder conjugate exponents, `(q - 1) (p - 2) + q = 2`. -/
private theorem sub_one_mul_sub_two_add {p q : ℝ} (hpq : p.HolderConjugate q) :
    (q - 1) * (p - 2) + q = 2 := by
  have := hpq.mul_eq_add
  linear_combination this

/-- Step 2, the exponents, pointwise: `t^(p-2) g² ≤ a^(p-2) g^q` where `t g^(q-1) < a`. -/
private theorem rpow_sub_two_mul_rpow_two_le {p q : ℝ} (hp : 2 < p) (hpq : p.HolderConjugate q)
    {g a t : ℝ≥0∞} (h : t * g ^ (q - 1) < a) :
    t ^ (p - 2) * g ^ (2 : ℝ) ≤ a ^ (p - 2) * g ^ q := by
  have hq : 1 < q := hpq.symm.lt
  have e := sub_one_mul_sub_two_add hpq
  calc t ^ (p - 2) * g ^ (2 : ℝ) = (t * g ^ (q - 1)) ^ (p - 2) * g ^ q := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ← ENNReal.rpow_mul, mul_assoc,
          ← ENNReal.rpow_add_of_nonneg _ _ (by nlinarith) (by linarith), e]
    _ ≤ _ := by gcongr

/-- Step 2, the integral in `t` for one pair `(x, y)`, with `g = |G(x, y)|` and `a = a(x)`. -/
private theorem lintegral_rpow_mul_ite_le {p q : ℝ} (hp : 2 < p) (hpq : p.HolderConjugate q)
    {g a : ℝ≥0∞} (hg : g ≠ ∞) (ha : a ≠ ∞) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 3)) *
      (if ENNReal.ofReal t * g ^ (q - 1) < a then g ^ (2 : ℝ) else 0) ≤
      ENNReal.ofReal (p - 2)⁻¹ * (a ^ (p - 2) * g ^ q) := by
  have hq : 1 < q := hpq.symm.lt
  have e := sub_one_mul_sub_two_add hpq
  rcases eq_or_ne g 0 with rfl | h0
  · simp
  have hr0 : g ^ (q - 1) ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, h0, hg]
  have hrt : g ^ (q - 1) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) hg
  set R : ℝ := (a / g ^ (q - 1)).toReal
  have hRe : ENNReal.ofReal R = a / g ^ (q - 1) := ENNReal.ofReal_toReal (ENNReal.div_ne_top ha hr0)
  have hR0 : 0 ≤ R := ENNReal.toReal_nonneg
  calc _ ≤ ∫⁻ t in Ioi (0 : ℝ), (Ioc 0 R).indicator
          (fun t ↦ ENNReal.ofReal (t ^ (p - 3)) * g ^ (2 : ℝ)) t := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
        split_ifs with h
        · rw [indicator_of_mem]
          refine ⟨ht, ?_⟩
          have := (ENNReal.lt_div_iff_mul_lt (.inl hr0) (.inl hrt)).2 h
          rw [← hRe] at this
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_lt ht)).1 this |>.le
        · simp
    _ = ∫⁻ t in Ioc 0 R, ENNReal.ofReal (t ^ (p - 3)) * g ^ (2 : ℝ) := by
        rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
        congr 2; ext t; simp
    _ = ENNReal.ofReal (R ^ (p - 2) / (p - 2)) * g ^ (2 : ℝ) := by
        rw [lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hg)]
        congr 1
        rw [← ofReal_integral_eq_lintegral_ofReal
          ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 3)).1)
          ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht ↦
            Real.rpow_nonneg ht.1.le _)), ← intervalIntegral.integral_of_le hR0,
          integral_rpow (.inl (by linarith)), show p - 3 + 1 = p - 2 by ring,
          Real.zero_rpow (by linarith), sub_zero]
    _ = _ := by
        rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 (by linarith)), mul_assoc,
          ← ENNReal.ofReal_rpow_of_nonneg hR0 (by linarith), hRe]
        congr 1
        rw [ENNReal.div_rpow_of_nonneg _ _ (by linarith), ← ENNReal.rpow_mul,
          ENNReal.div_eq_inv_mul, mul_right_comm, mul_comm (a ^ (p - 2)), ← ENNReal.rpow_neg,
          ← ENNReal.rpow_add _ _ h0 hg]
        congr 2; linarith

/-- Step 2: `t^(p-2)` times the tail is bounded by the weighted integral, so the tail is finite. -/
private theorem tailSq_lt_top {Z : Type*} [MeasurableSpace Z] {m : Measure Z} {p q : ℝ}
    (hp : 2 < p) (hpq : p.HolderConjugate q) {g w : Z → ℝ≥0∞}
    (h : ∫⁻ z, w z ^ (p - 2) * g z ^ q ∂m < ∞) {t : ℝ} (ht : 0 < t) :
    tailSq m q g w t < ∞ := by
  have hle : ENNReal.ofReal t ^ (p - 2) * tailSq m q g w t ≤
      ∫⁻ z, w z ^ (p - 2) * g z ^ q ∂m := by
    unfold tailSq
    rw [← lintegral_const_mul' _ _
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)]
    refine lintegral_mono fun z ↦ ?_
    split_ifs with hz
    · exact rpow_sub_two_mul_rpow_two_le hp hpq hz
    · simp
  refine lt_top_iff_ne_top.2 fun htop ↦ ?_
  rw [htop, ENNReal.mul_top (by simp [ENNReal.rpow_eq_zero_iff, ht])] at hle
  exact (hle.trans_lt h).ne rfl

/-- Step 2: measurability in `(t, z)` of the integrand of the tail, for Tonelli. -/
private theorem measurable_ite_tail {Z : Type*} [MeasurableSpace Z] (q : ℝ) {g w : Z → ℝ≥0∞}
    (hg : Measurable g) (hw : Measurable w) : Measurable fun x : ℝ × Z ↦
      (if ENNReal.ofReal x.1 * g x.2 ^ (q - 1) < w x.2 then g x.2 ^ (2 : ℝ) else 0) :=
  Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

/-- Step 2: the tail is a measurable function of the height `t`. -/
private theorem measurable_tailSq {Z : Type*} [MeasurableSpace Z] (m : Measure Z) [SFinite m]
    (q : ℝ) {g w : Z → ℝ≥0∞} (hg : Measurable g) (hw : Measurable w) :
    Measurable (tailSq m q g w) :=
  (measurable_ite_tail q hg hw).lintegral_prod_right'

/-- Step 2: the weighted integral in `t` of the tail, by Tonelli. -/
private theorem lintegral_rpow_mul_tailSq_le {Z : Type*} [MeasurableSpace Z] {m : Measure Z}
    [SFinite m] {p q : ℝ} (hp : 2 < p) (hpq : p.HolderConjugate q) {g w : Z → ℝ≥0∞}
    (hg : Measurable g) (hw : Measurable w) (hgf : ∀ z, g z ≠ ∞) (hwf : ∀ᵐ z ∂m, w z ≠ ∞) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 3)) * tailSq m q g w t ≤
      ENNReal.ofReal (p - 2)⁻¹ * ∫⁻ z, w z ^ (p - 2) * g z ^ q ∂m := by
  unfold tailSq
  simp_rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_lintegral_swap (by
    refine Measurable.aemeasurable ?_
    exact (by fun_prop : Measurable fun x : ℝ × Z ↦ ENNReal.ofReal (x.1 ^ (p - 3))).mul
      (measurable_ite_tail q hg hw))]
  refine lintegral_mono_ae ?_
  filter_upwards [hwf] with z hz
  exact lintegral_rpow_mul_ite_le hp hpq (hgf z) hz

/-- Step 2: `∬ a(x)^(p-2) |G|^q = ∫ a^(p-1)`, where `a(x) = ∫ |G(x, y)|^q dν(y)`. -/
private theorem lintegral_prod_rpow_sub_two_mul (μ : Measure X) (ν : Measure Y) [SFinite ν]
    {p q : ℝ} (hp : 2 < p) {g : X × Y → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, (∫⁻ y, g (z.1, y) ^ q ∂ν) ^ (p - 2) * g z ^ q ∂(μ.prod ν) =
      ∫⁻ x, (∫⁻ y, g (x, y) ^ q ∂ν) ^ (p - 1) ∂μ := by
  rw [lintegral_prod _ (by fun_prop)]
  refine lintegral_congr fun x ↦ ?_
  dsimp only
  rw [lintegral_const_mul _ (by fun_prop)]
  conv_lhs => arg 2; rw [← ENNReal.rpow_one (∫⁻ y, g (x, y) ^ q ∂ν)]
  rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one]; ring_nf

/-- Step 2 for both majorants: finiteness of the tails and the bound
`∫ t^(p-3) h(t) dt ≤ (A + B) / (p - 2)`. -/
private theorem tailSq_add_estimates (μ : Measure X) (ν : Measure Y) [SFinite μ]
    [SFinite ν] {p q : ℝ} (hp : 2 < p) (hpq : p.HolderConjugate q) {G : X → Y → 𝕜}
    (hG : Measurable (Function.uncurry G))
    (hA : ∫⁻ x, (∫⁻ y, ‖G x y‖ₑ ^ q ∂ν) ^ (p - 1) ∂μ < ∞)
    (hB : ∫⁻ y, (∫⁻ x, ‖G x y‖ₑ ^ q ∂μ) ^ (p - 1) ∂ν < ∞) :
    let h : ℝ → ℝ≥0∞ := fun t ↦
      tailSq (μ.prod ν) q (fun z ↦ ‖G z.1 z.2‖ₑ) (fun z ↦ ∫⁻ y, ‖G z.1 y‖ₑ ^ q ∂ν) t +
      tailSq (μ.prod ν) q (fun z ↦ ‖G z.1 z.2‖ₑ) (fun z ↦ ∫⁻ x, ‖G x z.2‖ₑ ^ q ∂μ) t
    (∀ t, 0 < t → h t < ∞) ∧
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 3)) * h t ≤
        ENNReal.ofReal (p - 2)⁻¹ * ((∫⁻ x, (∫⁻ y, ‖G x y‖ₑ ^ q ∂ν) ^ (p - 1) ∂μ) +
          ∫⁻ y, (∫⁻ x, ‖G x y‖ₑ ^ q ∂μ) ^ (p - 1) ∂ν) := by
  intro h
  have hg : Measurable fun z : X × Y ↦ ‖G z.1 z.2‖ₑ := hG.eNorm
  have ha : Measurable fun x ↦ ∫⁻ y, ‖G x y‖ₑ ^ q ∂ν := (hg.pow_const q).lintegral_prod_right'
  have hb : Measurable fun y ↦ ∫⁻ x, ‖G x y‖ₑ ^ q ∂μ := (hg.pow_const q).lintegral_prod_left'
  have haf : ∀ᵐ x ∂μ, ∫⁻ y, ‖G x y‖ₑ ^ q ∂ν ≠ ∞ := by
    filter_upwards [ae_lt_top (ha.pow_const _) hA.ne] with x hx htop
    simp [htop, show 0 < p - 1 by linarith] at hx
  have hbf : ∀ᵐ y ∂ν, ∫⁻ x, ‖G x y‖ₑ ^ q ∂μ ≠ ∞ := by
    filter_upwards [ae_lt_top (hb.pow_const _) hB.ne] with y hy htop
    simp [htop, show 0 < p - 1 by linarith] at hy
  have WA := lintegral_prod_rpow_sub_two_mul (q := q) μ ν hp hg
  have WB : ∫⁻ z, (∫⁻ x, ‖G x z.2‖ₑ ^ q ∂μ) ^ (p - 2) * ‖G z.1 z.2‖ₑ ^ q ∂(μ.prod ν) =
      ∫⁻ y, (∫⁻ x, ‖G x y‖ₑ ^ q ∂μ) ^ (p - 1) ∂ν := by
    rw [← lintegral_prod_swap]
    exact lintegral_prod_rpow_sub_two_mul (q := q) ν μ hp (hg.comp measurable_swap)
  refine ⟨fun t ht ↦ ENNReal.add_lt_top.2
    ⟨tailSq_lt_top hp hpq (WA.trans_lt hA) ht, tailSq_lt_top hp hpq (WB.trans_lt hB) ht⟩, ?_⟩
  have hm : Measurable fun t ↦ ENNReal.ofReal (t ^ (p - 3)) *
      tailSq (μ.prod ν) q (fun z ↦ ‖G z.1 z.2‖ₑ) (fun z ↦ ∫⁻ y, ‖G z.1 y‖ₑ ^ q ∂ν) t :=
    (by fun_prop : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ (p - 3))).mul
      (measurable_tailSq (μ.prod ν) q hg (ha.comp measurable_fst))
  simp only [h, mul_add]
  rw [lintegral_add_left hm, ← WA, ← WB]
  exact add_le_add
    (lintegral_rpow_mul_tailSq_le hp hpq hg (ha.comp measurable_fst) (fun _ ↦ eNorm_ne_top)
      (Measure.quasiMeasurePreserving_fst.ae haf))
    (lintegral_rpow_mul_tailSq_le hp hpq hg (hb.comp measurable_snd) (fun _ ↦ eNorm_ne_top)
      (Measure.quasiMeasurePreserving_snd.ae hbf))

/-- Steps 4 and 5: if for every `t > 0` the operator `T` is the sum of an operator of norm at most
`t` and one with `∑ σ_n² ≤ h t`, then counting and the layer cake formula bound `∑ σ_n(T)^p`. -/
private theorem tsum_singularValue_rpow_le_lintegral {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F)
    {p : ℝ} (hp : 0 < p) (h : ℝ → ℝ≥0∞)
    (H : ∀ t : ℝ, 0 < t → ∃ T₁ T₂ : E →L[𝕜] F, T = T₂ + T₁ ∧ ‖T₁‖ ≤ t ∧
      ∑' n, (T₂.singularValue n : ℝ≥0∞) ^ 2 ≤ h t) :
    ∑' n, (T.singularValue n : ℝ≥0∞) ^ p ≤
      ENNReal.ofReal (2 ^ p * p) * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 3)) * h t := by
  have e3 : ∑' n, (T.singularValue n : ℝ≥0∞) ^ p =
      ENNReal.ofReal (2 ^ p) * ∑' n, ENNReal.ofReal (((T.singularValue n : ℝ) / 2) ^ p) := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity),
      mul_div_cancel₀ _ two_ne_zero, coe_rpow_eq_ofReal _ hp.le]
  rw [e3, tsum_ofReal_rpow_eq_lintegral_count (fun n ↦ by positivity) hp, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  gcongr ENNReal.ofReal _ * ?_
  refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  obtain ⟨T₁, T₂, rfl, h1, h2⟩ := H t ht
  have hc : ENNReal.ofReal (t ^ 2) * Measure.count {n | t < ((T₂ + T₁).singularValue n : ℝ) / 2} ≤
      h t := by
    refine le_trans ?_ h2
    rw [← lintegral_count]
    refine le_trans ?_ (mul_meas_ge_le_lintegral measurable_from_top (ENNReal.ofReal (t ^ 2)))
    have hsub : {n | t < ((T₂ + T₁).singularValue n : ℝ) / 2} ⊆
        {n | ENNReal.ofReal (t ^ 2) ≤ (T₂.singularValue n : ℝ≥0∞) ^ 2} := ?_
    · exact mul_le_mul_right (measure_mono hsub) _
    intro n (hn : t < _)
    have h3 : ((T₂ + T₁).singularValue n : ℝ) ≤ T₂.singularValue n + ‖T₁‖ := by
      exact_mod_cast T₂.singularValue_add_le T₁ n
    have h4 : t ≤ T₂.singularValue n := by linarith
    change ENNReal.ofReal (t ^ 2) ≤ _
    rw [ENNReal.ofReal_pow ht.le, ← ENNReal.ofReal_coe_nnreal]
    gcongr
  calc _ = ENNReal.ofReal (t ^ (p - 3)) * (ENNReal.ofReal (t ^ 2) *
        Measure.count {n | t < ((T₂ + T₁).singularValue n : ℝ) / 2}) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_comm, ← Real.rpow_natCast t 2,
          ← Real.rpow_add ht]
        congr 3; push_cast; ring
    _ ≤ _ := by gcongr

/-- Russo's estimate for a jointly measurable kernel and `p > 2` (steps 1 to 5). -/
private theorem exists_isIntegralOperator_of_two_lt {p q : ℝ} (hp : 2 < p)
    (hpq : p.HolderConjugate q) (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    {G : X → Y → ℂ} (hG : Measurable (Function.uncurry G))
    (hA : mixedNormPow μ ν p q G < ∞) (hB : mixedNormPow ν μ p q (fun y x ↦ conj (G x y)) < ∞) :
    ∃ T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ, IsIntegralOperator μ ν G T ∧
      ∑' n, (T.singularValue n : ℝ≥0∞) ^ p ≤ ENNReal.ofReal (2 ^ p * p / (p - 2)) *
        (mixedNormPow μ ν p q G + mixedNormPow ν μ p q fun y x ↦ conj (G x y)) := by
  have hq : 1 < q := hpq.symm.lt
  have hpq1 : p / q = p - 1 := by have := hpq.mul_eq_add; field_simp; linarith
  have hA' : mixedNormPow μ ν p q G = ∫⁻ x, (∫⁻ y, ‖G x y‖ₑ ^ q ∂ν) ^ (p - 1) ∂μ := by
    simp [mixedNormPow, hpq1]
  have hB' : mixedNormPow ν μ p q (fun y x ↦ conj (G x y)) =
      ∫⁻ y, (∫⁻ x, ‖G x y‖ₑ ^ q ∂μ) ^ (p - 1) ∂ν := by simp [mixedNormPow, hpq1]
  rw [hA'] at hA ⊢; rw [hB'] at hB ⊢
  obtain ⟨hfin, hint⟩ := tailSq_add_estimates μ ν hp hpq hG hA hB
  have dec (t : ℝ) (ht : 0 < t) := exists_decomposition_at_height μ ν hq hG ht (hfin t ht)
  obtain ⟨T₁, T₂, hT, -, -⟩ := dec 1 one_pos
  refine ⟨T₂ + T₁, hT, ?_⟩
  have hp0 : 0 < p := by linarith
  refine (tsum_singularValue_rpow_le_lintegral (T₂ + T₁) hp0 _ fun t ht ↦ ?_).trans
    ((mul_le_mul_right hint _).trans_eq ?_)
  · obtain ⟨S₁, S₂, h1, h2, h3⟩ := dec t ht
    exact ⟨S₁, S₂, hT.unique h1, h2, h3⟩
  · rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← div_eq_mul_inv]

/-- Russo's estimate for `p = 2`: the operator is Hilbert–Schmidt. -/
private theorem exists_isIntegralOperator_two (μ : Measure X) (ν : Measure Y) [SigmaFinite μ]
    [SigmaFinite ν] {G : X → Y → ℂ} (hG : Measurable (Function.uncurry G))
    (hA : mixedNormPow μ ν 2 2 G < ∞) :
    ∃ T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ, IsIntegralOperator μ ν G T ∧
      ∑' n, (T.singularValue n : ℝ≥0∞) ^ (2 : ℝ) ≤ mixedNormPow μ ν 2 2 G := by
  have hg : Measurable fun z : X × Y ↦ ‖G z.1 z.2‖ₑ := hG.eNorm
  have hE : ∫⁻ z, ‖G z.1 z.2‖ₑ ^ (2 : ℝ) ∂(μ.prod ν) = mixedNormPow μ ν 2 2 G := by
    rw [lintegral_prod _ (hg.pow_const _).aemeasurable]
    simp [mixedNormPow]
  obtain ⟨T, hT, hHS⟩ := exists_isIntegralOperator_tsum_sq_eq (μ := μ) (ν := ν)
    hG.aestronglyMeasurable (hE.trans_lt hA)
  refine ⟨T, hT, ?_⟩
  simp only [ENNReal.rpow_two]
  exact (hHS.trans hE).le

/-- Steps 1 to 5 and the case `p = 2`: Russo's estimate for a jointly measurable kernel. -/
private theorem exists_isIntegralOperator_of_measurable {p q : ℝ} (hp : 2 ≤ p)
    (hpq : p.HolderConjugate q) (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    {G : X → Y → ℂ} (hG : Measurable (Function.uncurry G))
    (h₁ : mixedNormPow μ ν p q G < ∞) (h₂ : mixedNormPow ν μ p q (fun y x ↦ conj (G x y)) < ∞) :
    ∃ T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ, IsIntegralOperator μ ν G T ∧
      ∑' n, (T.singularValue n : ℝ≥0∞) ^ p ≤ ENNReal.ofReal (max 1 (2 ^ p * p / (p - 2))) *
        (mixedNormPow μ ν p q G + mixedNormPow ν μ p q fun y x ↦ conj (G x y)) := by
  rcases hp.eq_or_lt with rfl | hp'
  · obtain rfl : q = 2 := by have := hpq.mul_eq_add; linarith
    obtain ⟨T, hT, h⟩ := exists_isIntegralOperator_two μ ν hG h₁
    refine ⟨T, hT, h.trans (le_self_add.trans (le_mul_of_one_le_left zero_le ?_))⟩
    simp
  · obtain ⟨T, hT, h⟩ := exists_isIntegralOperator_of_two_lt hp' hpq μ ν hG h₁ h₂
    exact ⟨T, hT, h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)⟩

/-- **Russo's theorem** for a kernel on `X × Y`, with an estimate of the singular numbers in which
the constant is explicit and depends only on `p`. (For `p = 2` the quotient is `0` in Lean, and the
constant is `1`.) -/
theorem exists_integralOperator_tsum_singularValue_rpow_le {p q : ℝ} (hp : 2 ≤ p)
    (hpq : p.HolderConjugate q) (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    {G : X → Y → ℂ} (hG : AEStronglyMeasurable (Function.uncurry G) (μ.prod ν))
    (h₁ : mixedNormPow μ ν p q G < ∞)
    (h₂ : mixedNormPow ν μ p q (fun y x ↦ conj (G x y)) < ∞) :
    ∃ T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ,
      (∀ f : Lp ℂ 2 ν, (∀ᵐ x ∂μ, Integrable (fun y ↦ G x y * f y) ν) ∧
        T f =ᵐ[μ] fun x ↦ ∫ y, G x y * f y ∂ν) ∧
      ∑' n, (T.singularValue n : ℝ≥0∞) ^ p ≤ ENNReal.ofReal (max 1 (2 ^ p * p / (p - 2))) *
        (mixedNormPow μ ν p q G + mixedNormPow ν μ p q fun y x ↦ conj (G x y)) := by
  have hGG' : Function.uncurry G =ᵐ[μ.prod ν] Function.uncurry (Function.curry (hG.mk _)) :=
    hG.ae_eq_mk
  rw [mixedNormPow_congr_ae hGG'] at h₁ ⊢
  rw [mixedNormPow_adjoint_congr_ae hGG'] at h₂ ⊢
  obtain ⟨T, hT, h⟩ := exists_isIntegralOperator_of_measurable hp hpq μ ν
    (G := Function.curry (hG.mk _)) hG.stronglyMeasurable_mk.measurable h₁ h₂
  exact ⟨T, hT.congr_ae hGG'.symm, h⟩

/-- **Theorem 7** (Russo). Let `p ≥ 2`, `1/p + 1/q = 1` and let `μ` be `σ`-finite. If `G` and
`G*(x, y) = conj G(y, x)` are in `L^p(L^q)`, then the integral operator with kernel `G` is a bounded
operator on `L²(μ)` and it belongs to `S^p`. -/
theorem theorem7 (μ : Measure X) [SigmaFinite μ] {p q : ℝ} (hp : 2 ≤ p) (hpq : p.HolderConjugate q)
    {G : X → X → ℂ} (hG : AEStronglyMeasurable (Function.uncurry G) (μ.prod μ))
    (h₁ : mixedNormPow μ μ p q G < ∞) (h₂ : mixedNormPow μ μ p q (fun x y ↦ conj (G y x)) < ∞) :
    ∃ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ,
      (∀ f : Lp ℂ 2 μ, (∀ᵐ x ∂μ, Integrable (fun y ↦ G x y * f y) μ) ∧
        T f =ᵐ[μ] fun x ↦ ∫ y, G x y * f y ∂μ) ∧ MemSchatten p T := by
  obtain ⟨T, hT, h⟩ := exists_integralOperator_tsum_singularValue_rpow_le hp hpq μ μ hG h₁ h₂
  refine ⟨T, hT, (memSchatten_iff_tsum_lt_top (by linarith)).2 (h.trans_lt ?_)⟩
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨h₁, h₂⟩)

end FockHankel
