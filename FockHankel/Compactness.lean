/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHankel.Boundedness
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic

/-!
# Compactness of the Hankel operators (Theorem 4)

The multiplication operator `M f = g' ρ f` from `F²_φ` to `L²(e^{-2φ})`, its truncations, and the
characterization of the compact Hankel operators.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

@[expose] public noncomputable section

namespace FockHankel

variable {φ : ℂ → ℝ} {μ : Measure ℂ} {g : ℂ → ℂ}

/-- `M` is the operator of multiplication by `m`, from `F²_φ` to `L²(e^{-2φ})`. -/
def IsMulOperator (φ : ℂ → ℝ) (m : ℂ → ℂ) (M : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ)) : Prop :=
  ∀ f : fockSpace φ, M f =ᵐ[fockMeasure φ] fun z ↦ m z * (f : Lp ℂ 2 (fockMeasure φ)) z

/-- A set is totally bounded if every sequence in it has a Cauchy subsequence. -/
private theorem totallyBounded_of_forall_seq {α : Type*} [PseudoMetricSpace α] {s : Set α}
    (h : ∀ u : ℕ → α, (∀ n, u n ∈ s) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (u ∘ φ)) :
    TotallyBounded s := by
  refine Metric.totallyBounded_iff.2 fun ε hε ↦ ?_
  by_contra hne
  push Not at hne
  obtain ⟨u, hu⟩ : ∃ u : ℕ → α, ∀ n, u n ∈ s ∧ ∀ m < n, ε ≤ dist (u n) (u m) := by
    have H : ∀ t : Set α, t.Finite → ∃ x, x ∈ s ∧ ∀ y ∈ t, ε ≤ dist x y := by
      intro t ht
      obtain ⟨x, hxs, hx⟩ := Set.not_subset.1 (hne t ht)
      refine ⟨x, hxs, fun y hy ↦ le_of_not_gt fun hlt ↦ hx ?_⟩
      exact mem_iUnion₂.2 ⟨y, hy, hlt⟩
    obtain ⟨u, hu⟩ := seq_of_forall_finite_exists H
    exact ⟨u, fun n ↦ ⟨(hu n).1, fun m hm ↦ (hu n).2 _ (mem_image_of_mem u hm)⟩⟩
  obtain ⟨φ, hφ, hc⟩ := h u fun n ↦ (hu n).1
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hc ε hε
  exact (hN (N + 1) N.le_succ).not_ge ((hu _).2 _ (hφ N.lt_succ_self))

/-- A bounded operator into a Banach space is compact if the image of every sequence of the closed
unit ball has a Cauchy subsequence. -/
private theorem isCompactOperator_of_forall_seq {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (T : E →L[ℂ] F)
    (h : ∀ f : ℕ → E, (∀ n, ‖f n‖ ≤ 1) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq fun n ↦ T (f (φ n))) :
    IsCompactOperator T := by
  have htb : TotallyBounded (T '' closedBall 0 1) := by
    refine totallyBounded_of_forall_seq fun u hu ↦ ?_
    choose f hf hfu using hu
    obtain ⟨φ, hφ, hc⟩ := h f fun n ↦ mem_closedBall_zero_iff.1 (hf n)
    refine ⟨φ, hφ, ?_⟩
    simpa only [Function.comp_def, hfu] using hc
  exact (isCompactOperator_iff_isCompact_closure_image_closedBall (T : E →ₗ[ℂ] F) one_pos).2
    (htb.closure.isCompact_of_isClosed isClosed_closure)

/-- Multiplication by a bounded measurable function is a bounded operator. -/
theorem exists_isMulOperator (φ : ℂ → ℝ) {m : ℂ → ℂ} (hm : Measurable m) {B : ℝ}
    (hB : ∀ z, ‖m z‖ ≤ B) :
    ∃ M : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ), IsMulOperator φ m M ∧ ‖M‖ ≤ B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hbound : ∀ f : fockSpace φ, ∀ᵐ z ∂fockMeasure φ,
      ‖m z * (f : Lp ℂ 2 (fockMeasure φ)) z‖ ≤ B * ‖(f : Lp ℂ 2 (fockMeasure φ)) z‖ := by
    refine fun f ↦ .of_forall fun z ↦ ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _)
  have hmem : ∀ f : fockSpace φ,
      MemLp (fun z ↦ m z * (f : Lp ℂ 2 (fockMeasure φ)) z) 2 (fockMeasure φ) := fun f ↦
    (Lp.memLp (f : Lp ℂ 2 (fockMeasure φ))).of_le_mul
      (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) (hbound f)
  let M : fockSpace φ →ₗ[ℂ] Lp ℂ 2 (fockMeasure φ) :=
    { toFun := fun f ↦ (hmem f).toLp _
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add (f : Lp ℂ 2 (fockMeasure φ)) g] with z hz
        simp only [Submodule.coe_add, hz, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c (f : Lp ℂ 2 (fockMeasure φ))] with z hz
        simp only [SetLike.val_smul, hz, Pi.smul_apply, smul_eq_mul, mul_left_comm] }
  have hM : ∀ f, ‖M f‖ ≤ B * ‖f‖ := by
    refine fun f ↦ Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [(hmem f).coeFn_toLp, hbound f] with z hz h
    change ‖(hmem f).toLp _ z‖ ≤ _
    rwa [hz]
  exact ⟨M.mkContinuous B hM, fun f ↦ (hmem f).coeFn_toLp, M.mkContinuous_norm_le hB0 hM⟩

/-- The truncated multiplication operator is compact, by Montel's theorem. -/
theorem isCompactOperator_of_bounded_support (hφ : IsDoublingWeight φ μ) {m : ℂ → ℂ} {B R : ℝ}
    (hB : ∀ z, ‖m z‖ ≤ B) (hR : ∀ z, R ≤ ‖z‖ → m z = 0)
    {M : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ)} (hM : IsMulOperator φ m M) :
    IsCompactOperator M := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hφc : Continuous φ := hφ.continuous
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨K, hK, -⟩ := existsUnique_isBergmanKernel hφc
  obtain ⟨D, hD, hdiag⟩ := WeightedFock.proposition2_10 Cd
  have hsqrt : ∀ w, 0 < Real.sqrt ‖K w w‖ := by
    intro w
    have hρ := (hφ.isDoublingMeasure hd).massRadius_pos w
    exact Real.sqrt_pos.2 (lt_of_lt_of_le (by positivity) (hdiag φ μ hφ hd K hK w).1)
  refine isCompactOperator_of_forall_seq M fun f hf ↦ ?_
  choose h hh hfh using fun n ↦ (f n).property
  have hpt : ∀ n w, ‖h n w‖ ≤ Real.sqrt ‖K w w‖ := by
    intro n w
    have h1 := norm_inner_le_norm (𝕜 := ℂ) (kernelVec hφ hK w) (f n)
    rw [inner_kernelVec hφ hK w (hh n) (hfh n), norm_kernelVec, one_mul, norm_div, norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (hsqrt w)] at h1
    exact h1.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) (hf n))
  have hKc : Continuous fun w ↦ Real.sqrt ‖K w w‖ :=
    ((hK.continuous hφc).comp (continuous_id.prodMk continuous_id)).norm.sqrt
  have hlb : TauCeti.IsLocallyBoundedOn h univ := by
    refine TauCeti.isLocallyBoundedOn_def.mpr fun S _ hS ↦ ?_
    obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hKc.continuousOn
    exact ⟨C, fun n w hw ↦ (hpt n w).trans ((le_abs_self _).trans (hC w hw))⟩
  obtain ⟨ψ, G, hψ, -, hG⟩ := TauCeti.montel isOpen_univ (fun n ↦ (hh n).differentiableOn) hlb
  refine ⟨ψ, hψ, ?_⟩
  have hunif : TendstoUniformlyOn (fun n ↦ h (ψ n)) G atTop (closedBall 0 R) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).1 hG _ (subset_univ _)
      (isCompact_closedBall _ _)
  have hfin : fockMeasure φ (closedBall 0 R) ≠ ∞ := by
    have hc : Continuous fun z ↦ Real.exp (-2 * φ z) := by fun_prop
    rw [fockMeasure, withDensity_apply _ measurableSet_closedBall]
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).lintegral_lt_top.ne
  set V := (fockMeasure φ).real (closedBall 0 R) ^ (1 / (2 : ℝ≥0∞).toReal) with hV
  have hV0 : 0 ≤ V := by positivity
  refine Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
  set δ := ε / (2 * (B * V + 1))
  have hδ0 : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.1 hunif.uniformCauchySeqOn δ hδ0
  refine ⟨N, fun j hj k hk ↦ ?_⟩
  set v := indicatorConstLp (μ := fockMeasure φ) 2 measurableSet_closedBall hfin (B * δ)
    with hv
  have hnv : ‖v‖ = B * δ * V := by
    rw [hv, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top,
      Real.norm_of_nonneg (by positivity), hV]
  have hle : ‖M (f (ψ j)) - M (f (ψ k))‖ ≤ ‖v‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [Lp.coeFn_sub (M (f (ψ j))) (M (f (ψ k))), hM (f (ψ j)), hM (f (ψ k)),
      hfh (ψ j), hfh (ψ k), indicatorConstLp_coeFn (μ := fockMeasure φ) (p := 2)
        (hs := measurableSet_closedBall) (hμs := hfin) (c := B * δ)] with z h1 h2 h3 h4 h5 h6
    rw [h1, Pi.sub_apply, h2, h3, h4, h5, ← mul_sub, hv, h6]
    by_cases hz : z ∈ closedBall (0 : ℂ) R
    · rw [indicator_of_mem hz, norm_mul, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul (hB z) ?_ (norm_nonneg _) hB0
      rw [← dist_eq_norm]
      exact (hN j hj k hk z hz).le
    · rw [mem_closedBall_zero_iff, not_le] at hz
      rw [hR z hz.le, zero_mul, norm_zero]
      exact norm_nonneg _
  rw [dist_eq_norm]
  refine (hle.trans_eq hnv).trans_lt ?_
  have h2 : δ * (2 * (B * V + 1)) = ε := div_mul_cancel₀ _ (by positivity)
  have h3 : 0 ≤ B * V := mul_nonneg hB0 hV0
  nlinarith [mul_nonneg hδ0.le h3]

/-- `M f = m f` is compact if `m` is continuous and tends to `0` at infinity. -/
theorem isCompactOperator_of_tendsto_zero (hφ : IsDoublingWeight φ μ) {m : ℂ → ℂ}
    (hm : Continuous m) (h0 : Tendsto m (cocompact ℂ) (𝓝 0))
    {M : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ)} (hM : IsMulOperator φ m M) :
    IsCompactOperator M := by
  have hsmall : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → ‖m z‖ ≤ ε := by
    intro ε hε
    obtain ⟨S, hS, hsub⟩ := mem_cocompact.1 (h0.eventually (closedBall_mem_nhds 0 hε))
    obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall 0
    refine ⟨R, fun z hz ↦ mem_closedBall_zero_iff.1 (hsub fun hzS ↦ ?_)⟩
    exact hz.not_ge (mem_closedBall_zero_iff.1 (hR hzS))
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ z, ‖m z‖ ≤ B := by
    obtain ⟨R, hR⟩ := hsmall 1 one_pos
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hm.continuousOn
    refine ⟨max C 1, fun z ↦ ?_⟩
    rcases le_or_gt ‖z‖ R with h | h
    · exact (hC z (mem_closedBall_zero_iff.2 h)).trans (le_max_left _ _)
    · exact (hR z h).trans (le_max_right _ _)
  set mn : ℕ → ℂ → ℂ := fun n ↦ (closedBall 0 (n : ℝ)).indicator m
  have hmnB : ∀ n z, ‖mn n z‖ ≤ B := fun n z ↦ (norm_indicator_le_norm_self _ _).trans (hB z)
  choose Mn hMn using fun n ↦ exists_isMulOperator φ
    (hm.measurable.indicator measurableSet_closedBall) (hmnB n)
  have hcomp : ∀ n, IsCompactOperator (Mn n) := by
    refine fun n ↦ isCompactOperator_of_bounded_support hφ (R := (n : ℝ) + 1) (hmnB n)
      (fun z hz ↦ indicator_of_notMem (fun h ↦ ?_) _) (hMn n).1
    rw [mem_closedBall_zero_iff] at h
    linarith
  refine isCompactOperator_of_tendsto (l := atTop) (F := Mn) ?_ (.of_forall hcomp)
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨R, hR⟩ := hsmall (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_ge R
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity : 0 ≤ ε / 2)
    fun f ↦ ?_) (half_lt_self hε)
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (Mn n f) (M f), (hMn n).1 f, hM f] with z h1 h2 h3
  change ‖(Mn n f - M f : Lp ℂ 2 (fockMeasure φ)) z‖ ≤ _
  rw [h1, Pi.sub_apply, h2, h3, ← sub_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  by_cases hz : z ∈ closedBall (0 : ℂ) n
  · simp only [indicator_of_mem hz, sub_self, norm_zero]
    positivity
  · simp only [indicator_of_notMem hz, zero_sub, norm_neg]
    rw [mem_closedBall_zero_iff, not_le] at hz
    exact hR z ((hN.trans (Nat.cast_le.2 hn)).trans_lt hz)

/-- The estimate **(7)**, a case of the theorem of Riesz and Tamarkin: on a relatively compact
subset of `L²(ν)` the integrals of `|f|²` outside large discs are uniformly small. -/
theorem exists_setLIntegral_compl_ball_le {ν : Measure ℂ} {S : Set (Lp ℂ 2 ν)}
    (hS : TotallyBounded S) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ f ∈ S, ∫⁻ z in (ball 0 R)ᶜ, ‖f z‖ₑ ^ 2 ∂ν ≤ ε := by
  have hsq : ∀ (f : ℂ → ℂ) (ν' : Measure ℂ), AEStronglyMeasurable f ν' →
      ∫⁻ z, ‖f z‖ₑ ^ 2 ∂ν' = eLpNorm f 2 ν' ^ 2 := by
    intro f ν' hf
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  set e := min ε 1
  have he0 : 0 < e := lt_min hε one_pos
  have hetop : e ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  set r := Real.sqrt e.toReal with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (ENNReal.toReal_pos he0.ne' hetop)
  have hre : ENNReal.ofReal r ^ 2 = e := by
    rw [← ENNReal.ofReal_pow hr0.le, hr, Real.sq_sqrt ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hetop]
  obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.1 hS (r / 2) (by positivity)
  have htail : ∀ g : Lp ℂ 2 ν, ∀ᶠ n : ℕ in atTop,
      eLpNorm g 2 (ν.restrict (ball 0 (n : ℝ))ᶜ) ≤ ENNReal.ofReal (r / 2) := by
    intro g
    set τ := ν.withDensity fun z ↦ ‖g z‖ₑ ^ 2 with hτ
    have hfin : IsFiniteMeasure τ := by
      refine isFiniteMeasure_withDensity ?_
      rw [hsq _ _ (Lp.aestronglyMeasurable g)]
      exact ENNReal.pow_ne_top (Lp.eLpNorm_ne_top g)
    have hlim : Tendsto (fun n : ℕ ↦ τ (ball 0 (n : ℝ))ᶜ) atTop (𝓝 0) := by
      have h0 : ⋂ n : ℕ, (ball (0 : ℂ) n)ᶜ = ∅ := by
        rw [← compl_iUnion, iUnion_ball_nat, compl_univ]
      have h := tendsto_measure_iInter_atTop (μ := τ) (s := fun n : ℕ ↦ (ball (0 : ℂ) n)ᶜ)
        (fun _ ↦ measurableSet_ball.compl.nullMeasurableSet)
        (fun a b hab ↦ compl_subset_compl.2 (ball_subset_ball (Nat.cast_le.2 hab)))
        ⟨0, measure_ne_top _ _⟩
      rwa [h0, measure_empty] at h
    have hpos : 0 < ENNReal.ofReal (r / 2) ^ 2 :=
      ENNReal.pow_pos (ENNReal.ofReal_pos.2 (by positivity)) _
    filter_upwards [hlim.eventually_le_const hpos] with n hn
    rw [hτ, withDensity_apply _ measurableSet_ball.compl,
      hsq _ _ (Lp.aestronglyMeasurable g).restrict] at hn
    exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 hn
  obtain ⟨n, hn⟩ := (ht.eventually_all.2 fun g _ ↦ htail g).exists
  refine ⟨n, fun f hf ↦ ?_⟩
  obtain ⟨g, hg, hfg⟩ := mem_iUnion₂.1 (hcover hf)
  have hmf : AEStronglyMeasurable f (ν.restrict (ball 0 (n : ℝ))ᶜ) :=
    (Lp.aestronglyMeasurable f).restrict
  have h1 : eLpNorm (⇑f - ⇑g) 2 (ν.restrict (ball 0 (n : ℝ))ᶜ) ≤ ENNReal.ofReal (r / 2) := by
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    rw [← Lp.edist_def, edist_dist]
    exact ENNReal.ofReal_le_ofReal (mem_ball.1 hfg).le
  have h2 : eLpNorm f 2 (ν.restrict (ball 0 (n : ℝ))ᶜ) ≤ ENNReal.ofReal r := by
    calc eLpNorm f 2 (ν.restrict (ball 0 (n : ℝ))ᶜ)
        = eLpNorm ((⇑f - ⇑g) + ⇑g) 2 (ν.restrict (ball 0 (n : ℝ))ᶜ) := by rw [sub_add_cancel]
      _ ≤ ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) :=
        (eLpNorm_add_le one_le_two).trans (add_le_add h1 (hn g hg))
      _ = ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  rw [hsq _ _ hmf]
  refine (pow_le_pow_left h2 2).trans ?_
  rw [hre]
  exact min_le_left _ _

/-- **Theorem 4**: the Hankel operator with symbol `ḡ` is compact if and only if
`|g'(λ)| ρ(λ) → 0` when `|λ| → ∞`. -/
theorem theorem4 (hφ : IsDoublingWeight φ μ) (hg : Differentiable ℂ g) :
    (∃ T : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ),
        IsHankelOperator φ g T ∧ IsCompactOperator T) ↔
      Tendsto (fun z ↦ ‖deriv g z‖ * massRadius μ z) (cocompact ℂ) (𝓝 0) := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  have hμ := hφ.isDoublingMeasure hd
  have hρ := hμ.massRadius_pos
  constructor
  · rintro ⟨T, hT, hTc⟩
    obtain ⟨K, hK, -⟩ := existsUnique_isBergmanKernel hφ.continuous
    obtain ⟨α₀, hα₀, hlow⟩ := le_setLIntegral_hankel_kernel Cd
    set α := min α₀ (1 / 4)
    have hα0 : 0 < α := lt_min hα₀ (by norm_num)
    obtain ⟨c, hc, hlow'⟩ := hlow α hα0 (min_le_left _ _)
    have hS : TotallyBounded (T '' closedBall 0 1) :=
      (IsCompactOperator.isCompact_closure_image_closedBall
        (f := (T : fockSpace φ →ₗ[ℂ] Lp ℂ 2 (fockMeasure φ))) hTc 1).totallyBounded
        |>.subset subset_closure
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    set η := c * ε ^ 2 / 2 with hη
    have hη0 : 0 < η := by positivity
    obtain ⟨R, hR⟩ := exists_setLIntegral_compl_ball_le hS (ENNReal.ofReal_pos.2 hη0)
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop
      (2 * |R| + massRadius μ 0)] with w hw
    have hTk : T (kernelVec hφ hK w) ∈ T '' closedBall 0 1 :=
      mem_image_of_mem _ (mem_closedBall_zero_iff.2 (norm_kernelVec hφ hK w).le)
    have hsub : ball w (α * massRadius μ w) ⊆ (ball 0 R)ᶜ := by
      intro z hz
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
      have h1 : massRadius μ w ≤ massRadius μ 0 + ‖w‖ := by
        simpa using massRadius_le_add_dist μ w 0
      have h2 : α * massRadius μ w ≤ 1 / 4 * (massRadius μ 0 + ‖w‖) :=
        mul_le_mul (min_le_right _ _) h1 (hρ w).le (by norm_num)
      have h3 : ‖w‖ - ‖z‖ ≤ α * massRadius μ w := by
        refine (norm_sub_norm_le w z).trans ?_
        rw [← dist_eq_norm, dist_comm]
        exact (mem_ball.1 hz).le
      have := le_abs_self R
      have := abs_nonneg R
      have := hρ 0
      linarith
    have h1 : ENNReal.ofReal (c * (‖deriv g w‖ * massRadius μ w) ^ 2) ≤ ENNReal.ofReal η := by
      refine (hlow' φ μ hφ hd K hK g hg w).trans (le_trans ?_ (hR _ hTk))
      refine le_of_eq_of_le (lintegral_congr_ae (ae_restrict_of_ae ?_)) (lintegral_mono_set hsub)
      filter_upwards [hT.apply_normKernel hφ hK hg w (coeFn_kernelVec hφ hK w)] with z hz
      rw [hz]
    rw [ENNReal.ofReal_le_ofReal_iff hη0.le] at h1
    have h0 : 0 ≤ ‖deriv g w‖ * massRadius μ w := mul_nonneg (norm_nonneg _) (hρ w).le
    rw [Real.dist_0_eq_abs, abs_of_nonneg h0]
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    have h4 : (‖deriv g w‖ * massRadius μ w) ^ 2 ≤ ε ^ 2 / 2 := by
      refine le_of_mul_le_mul_left (h1.trans_eq ?_) hc
      rw [hη]
      ring
    exact h4.trans_lt (half_lt_self (by positivity))
  · intro h
    set m : ℂ → ℂ := fun z ↦ deriv g z * (massRadius μ z : ℂ) with hm
    have hρc : Continuous (massRadius μ) :=
      (LipschitzWith.of_le_add (massRadius_le_add_dist μ)).continuous
    have hmc : Continuous m :=
      (hg.contDiff.continuous_deriv le_rfl (n := 1)).mul (continuous_ofReal.comp hρc)
    have hnorm : ∀ z, ‖m z‖ = ‖deriv g z‖ * massRadius μ z := fun z ↦ by
      rw [hm, norm_mul, norm_real, Real.norm_of_nonneg (hρ z).le]
    have hm0 : Tendsto m (cocompact ℂ) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 (h.congr fun z ↦ (hnorm z).symm)
    obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ z, ‖m z‖ ≤ B := by
      obtain ⟨B, hB⟩ := (ZeroAtInftyContinuousMap.isBounded_range
        ⟨⟨m, hmc⟩, hm0⟩).exists_norm_le
      exact ⟨B, fun z ↦ hB _ ⟨z, rfl⟩⟩
    obtain ⟨T, hT⟩ := (theorem3 hφ hg).2 ⟨B, fun z ↦ (hnorm z).symm.trans_le (hB z)⟩
    obtain ⟨M, hM, -⟩ := exists_isMulOperator φ hmc.measurable hB
    have hMc := isCompactOperator_of_tendsto_zero hφ hmc hm0 hM
    obtain ⟨C, hC, hbound⟩ := norm_hankel_apply_le Cd
    have hTM : ∀ f : fockSpace φ, ‖T f‖ ≤ C * ‖M f‖ := by
      intro f
      have h1 := hbound φ μ hφ hd g hg T hT f
      rw [← eLpNorm_congr_ae (hM f)] at h1
      rw [Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h1.trans_eq ?_)
      rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    refine ⟨T, hT, isCompactOperator_of_forall_seq T fun f hf ↦ ?_⟩
    obtain ⟨y, -, ψ, hψ, hlim⟩ :=
      (IsCompactOperator.isCompact_closure_image_closedBall
        (f := (M : fockSpace φ →ₗ[ℂ] Lp ℂ 2 (fockMeasure φ))) hMc 1).tendsto_subseq
        (x := fun n ↦ M (f n)) fun n ↦
          subset_closure (mem_image_of_mem _ (mem_closedBall_zero_iff.2 (hf n)))
    refine ⟨ψ, hψ, Metric.cauchySeq_iff.2 fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq (ε / C) (by positivity)
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    have h1 := hN j hj k hk
    rw [dist_eq_norm, Function.comp_apply, Function.comp_apply, ← map_sub, lt_div_iff₀' hC] at h1
    rw [dist_eq_norm, ← map_sub]
    exact (hTM _).trans_lt h1

end FockHankel
