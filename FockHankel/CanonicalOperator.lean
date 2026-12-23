/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHankel.SchattenHankel
public import FockHankel.Russo
import TauCeti.MeasureTheory.Function.WeightL2Isometry
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# The canonical solution operator in Schatten classes (Section 4)

The canonical solution operator `N` of `∂̄` on `L²(e^{-2φ})` is never Hilbert–Schmidt, and for
`p > 2` it belongs to `S^p` if and only if `∫ ρ^{p-2} dm < ∞`; the same holds for its restriction to
`F²_φ`.

On `F²_φ` this is Theorem 5 for the symbol `g(z) = z`, which gives necessity on `L²(e^{-2φ})`. For
sufficiency, the kernel of `N` satisfies the estimates of Theorem 6, so Russo's theorem (Theorem 7)
applies after conjugation by the unitary operator `f ↦ f e^{-φ}` onto `L²(dm)`.

Reference: O. Constantin and J. Ortega-Cerdà, *Some spectral properties of the canonical solution
operator to `∂̄` on weighted Fock spaces*, J. Math. Anal. Appl. **377** (2011), 353–361, Section 4
and Theorem 8.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

@[expose] public noncomputable section

namespace FockHankel

variable {φ : ℂ → ℝ} {μ : Measure ℂ}

/-- **The first statement of Section 4**: the restriction to `F²_φ` of the canonical solution
operator is in `S^p`, `p > 2`, if and only if `∫ ρ^{p-2} dm < ∞`. -/
theorem canonical_fockSpace_memSchatten_iff (hφ : IsDoublingWeight φ μ) {p : ℝ} (hp : 2 < p) :
    (∃ T : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ), (∀ f : fockSpace φ,
        IsCanonicalSolution φ (f : Lp ℂ 2 (fockMeasure φ)) (T f)) ∧ MemSchatten p T) ↔
      ∫⁻ z, ENNReal.ofReal (massRadius μ z ^ (p - 2)) < ∞ := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  have hμ := hφ.isDoublingMeasure hd
  have h := theorem5 hφ (g := fun z ↦ z) differentiable_id hp
  simp only [isHankelOperator_id_iff hφ] at h
  rw [h]
  have : ∀ z, (‖deriv (fun z : ℂ ↦ z) z‖ * massRadius μ z) ^ p / massRadius μ z ^ 2 =
      massRadius μ z ^ (p - 2) := fun z ↦ by
    have := hμ.massRadius_pos z
    rw [deriv_id'', norm_one, one_mul, Real.rpow_sub this, Real.rpow_two]
  simp only [this]

/-- The restriction to `F²_φ` of the canonical solution operator is never Hilbert–Schmidt, nor in
`S^p` for any `p ≤ 2`. -/
theorem canonical_fockSpace_not_memSchatten (hφ : IsDoublingWeight φ μ) {p : ℝ} (hp : 0 < p)
    (hp2 : p ≤ 2) (T : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ))
    (hT : ∀ f : fockSpace φ, IsCanonicalSolution φ (f : Lp ℂ 2 (fockMeasure φ)) (T f)) :
    ¬ MemSchatten p T := by
  intro hS
  obtain ⟨a, ha⟩ := theorem5_hilbertSchmidt hφ (g := fun z ↦ z) differentiable_id (T := T)
    ((isHankelOperator_id_iff hφ T).2 hT) hp hp2 hS
  exact zero_ne_one ((ha 0).trans (ha 1).symm)

/-- The integral of `|ζ - z|^{-q}`, `q < 2`, on the disc `D(z, R)`. -/
private theorem setLIntegral_ball_dist_rpow {q R : ℝ} (hq2 : q < 2) (hR : 0 ≤ R) (z : ℂ) :
    ∫⁻ ζ in ball z R, ENNReal.ofReal (dist ζ z ^ (-q)) =
      ENNReal.ofReal (2 * Real.pi * (R ^ (2 - q) / (2 - q))) := by
  have hs : -(Module.finrank ℝ ℂ : ℝ) < -q := by
    rw [Complex.finrank_real_complex, Nat.cast_ofNat]; linarith
  have h1 : volume.real (ball (0 : ℂ) 1) = Real.pi := by
    simp [Measure.real, Complex.volume_ball]
  simp only [dist_eq_norm']
  rw [← ofReal_integral_eq_lintegral_ofReal (TauCeti.integrableOn_norm_sub_rpow_ball hs z)
      (.of_forall fun _ ↦ by positivity), TauCeti.integral_norm_sub_rpow_ball hs hR z, h1,
    Complex.finrank_real_complex, Nat.cast_ofNat, ← sub_eq_add_neg]

/-- The integral far from the diagonal: `∫ ρ(ζ)^{s-2} exp(-q d(z,ζ)^ε) dm(ζ) ≲ ρ(z)^s`. -/
private theorem lintegral_rpow_mul_exp_phiDist_le (Cd : ℝ≥0) {ε q s : ℝ} (hε : 0 < ε)
    (hq : 0 < q) :
    ∃ A : ℝ, 0 < A ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z,
      ∫⁻ ζ, ENNReal.ofReal (massRadius μ ζ ^ (s - 2) * Real.exp (-(q * phiDist μ z ζ ^ ε))) ≤
        ENNReal.ofReal (A * massRadius μ z ^ s) := by
  obtain ⟨C, hC, h⟩ := massRadius_rpow_mul_exp_le Cd hε hq s
  obtain ⟨D, hD, h'⟩ := lemma2_7 Cd hε (half_pos hq) le_rfl
  refine ⟨C * D, by positivity, fun μ hμ z ↦ ?_⟩
  have hz := hμ.massRadius_pos z
  have h2 := (h' μ hμ z).2
  have hm : Measurable fun z ↦ ENNReal.ofReal ((massRadius μ z ^ 2)⁻¹) :=
    ENNReal.measurable_ofReal.comp
      ((AnalysisToolkit.continuous_massRadius μ).measurable.pow_const 2).inv
  rw [sigmaMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hm
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at h2
  calc _ ≤ ∫⁻ ζ, ENNReal.ofReal (C * massRadius μ z ^ s) *
          (ENNReal.ofReal ((massRadius μ ζ ^ 2)⁻¹) * ENNReal.ofReal
            (dist ζ z ^ (0 : ℝ) * Real.exp (-(q / 2 * phiDist μ ζ z ^ ε)))) := by
        refine lintegral_mono fun ζ ↦ ?_
        have hζ := hμ.massRadius_pos ζ
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.rpow_sub hζ, Real.rpow_two, Real.rpow_zero, one_mul, phiDist_comm μ ζ z]
        have := mul_le_mul_of_nonneg_left (h μ hμ z ζ)
          (inv_nonneg.2 (sq_nonneg (massRadius μ ζ)))
        calc _ = _ := by rw [div_eq_inv_mul, mul_assoc]
          _ ≤ _ := this
          _ = _ := by ring
    _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (mul_le_mul_right h2 _).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_zero]
        exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-- The pointwise bounds for `|G(z, ζ)|^q`, `z ≠ ζ`, near and far from the diagonal. -/
private theorem enorm_rpow_le_of_hasKernelBound {C ε q : ℝ} (hC : 0 < C) (hq : 0 < q)
    {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {G : ℂ → ℂ → ℂ} (hG : HasKernelBound μ C ε G)
    {z ζ : ℂ} (hne : z ≠ ζ) :
    (dist z ζ < 2 * massRadius μ z ∧
      ‖G z ζ‖ₑ ^ q ≤ ENNReal.ofReal (C ^ q) * ENNReal.ofReal (dist z ζ ^ (-q))) ∨
    ‖G z ζ‖ₑ ^ q ≤ ENNReal.ofReal (C ^ q) * ENNReal.ofReal (massRadius μ z ^ (-q) *
      Real.exp (-(q * phiDist μ z ζ ^ ε))) := by
  have hz := hμ.massRadius_pos z
  have hd : 0 < dist z ζ := dist_pos.2 hne
  have e : ‖G z ζ‖ₑ ^ q = ENNReal.ofReal (‖G z ζ‖ ^ q) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
  rw [e, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  rcases le_total (dist z ζ) (massRadius μ z) with h | h
  · refine .inl ⟨by linarith, ENNReal.ofReal_le_ofReal ?_⟩
    rw [Real.rpow_neg hd.le, ← Real.inv_rpow hd.le, ← Real.mul_rpow hC.le (by positivity)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hG.near z ζ hne h) hq.le
  · refine .inr (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.rpow_neg hz.le, ← Real.inv_rpow hz.le, show -(q * phiDist μ z ζ ^ ε) =
      -phiDist μ z ζ ^ ε * q by ring, Real.exp_mul, ← mul_assoc,
      ← Real.mul_rpow hC.le (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hG.far z ζ h) hq.le

/-- One row or column in the proof of Theorem 8: if, off the point `w`, `f` is bounded by
`|x - w|^{-q}` on the disc `D(w, t ρ(w))` plus a function `F` with `∫ F ≲ ρ(w)^{2-q}`, then
`∫ f ≲ ρ(w)^{2-q}`. -/
private theorem lintegral_le_of_le_near_add_far {C q t A : ℝ} (hC : 0 < C) (hq2 : q < 2)
    (ht : 0 < t) (hA : 0 ≤ A) {w : ℂ} (hw : 0 < massRadius μ w) {f F : ℂ → ℝ≥0∞}
    (hf : ∀ x, x ≠ w → f x ≤ ENNReal.ofReal (C ^ q) *
      ((ball w (t * massRadius μ w)).indicator
        (fun x ↦ ENNReal.ofReal (dist x w ^ (-q))) x + F x))
    (hF : ∫⁻ x, F x ≤ ENNReal.ofReal (A * massRadius μ w ^ (2 - q))) :
    ∫⁻ x, f x ≤
      ENNReal.ofReal (C ^ q * (2 * Real.pi / (2 - q) * t ^ (2 - q) + A) *
        massRadius μ w ^ (2 - q)) := by
  have : 0 < 2 - q := by linarith
  have hm : Measurable fun x ↦ (ball w (t * massRadius μ w)).indicator
      (fun x ↦ ENNReal.ofReal (dist x w ^ (-q))) x :=
    (ENNReal.measurable_ofReal.comp
      ((measurable_id.dist measurable_const).pow_const _)).indicator measurableSet_ball
  refine (lintegral_mono_ae (g := fun x ↦ ENNReal.ofReal (C ^ q) *
    ((ball w (t * massRadius μ w)).indicator (fun x ↦ ENNReal.ofReal (dist x w ^ (-q))) x +
      F x)) ?_).trans ?_
  · filter_upwards [compl_mem_ae_iff.2 (measure_singleton w)] with x hx
    exact hf x hx
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm,
    lintegral_indicator measurableSet_ball, setLIntegral_ball_dist_rpow hq2 (by positivity)]
  refine (mul_le_mul_right (add_le_add_right hF _) _).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow ht.le hw.le]
  ring_nf

/-- The estimates of the proof of Theorem 8, first the rows and then the columns: a kernel that
satisfies the estimates of Theorem 6 has `∫ |C(z, ζ)|^q dm(ζ) ≤ A ρ(z)^{2-q}` and
`∫ |C(z, ζ)|^q dm(z) ≤ A ρ(ζ)^{2-q}` for `0 < q < 2`. -/
theorem lintegral_kernel_rpow_le (Cd : ℝ≥0) {C ε q : ℝ} (hC : 0 < C) (hε : 0 < ε) (hq : 0 < q)
    (hq2 : q < 2) :
    ∃ A : ℝ, 0 < A ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ G : ℂ → ℂ → ℂ,
      HasKernelBound μ C ε G →
        (∀ z, ∫⁻ ζ, ‖G z ζ‖ₑ ^ q ≤ ENNReal.ofReal (A * massRadius μ z ^ (2 - q))) ∧
          ∀ ζ, ∫⁻ z, ‖G z ζ‖ₑ ^ q ≤ ENNReal.ofReal (A * massRadius μ ζ ^ (2 - q)) := by
  obtain ⟨A₁, hA₁, h₁⟩ := lintegral_rpow_mul_exp_phiDist_le Cd (s := 2) hε hq
  obtain ⟨A₂, hA₂, h₂⟩ := lintegral_rpow_mul_exp_phiDist_le Cd (s := 2 - q) hε hq
  obtain ⟨c, hc, h₃⟩ := lemma2 Cd 2
  set N : ℝ := 2 * Real.pi / (2 - q)
  have : 0 < N := div_pos (by positivity) (by linarith)
  set B₁ : ℝ := C ^ q * (N * 2 ^ (2 - q) + A₁)
  set B₂ : ℝ := C ^ q * (N * (2 * c) ^ (2 - q) + A₂)
  have hB₁0 : 0 < B₁ := by positivity
  have hB₂0 : 0 < B₂ := by positivity
  refine ⟨B₁ + B₂, by positivity, fun μ hμ G hG ↦ ⟨fun z ↦ ?_, fun ζ ↦ ?_⟩⟩
  · have hz := hμ.massRadius_pos z
    refine (lintegral_le_of_le_near_add_far (t := 2) (A := A₁) (w := z) hC hq2 two_pos hA₁.le hz
      (F := fun ζ ↦ ENNReal.ofReal (massRadius μ z ^ (-q)) * ENNReal.ofReal
        (massRadius μ ζ ^ ((2 : ℝ) - 2) * Real.exp (-(q * phiDist μ z ζ ^ ε))))
      (fun ζ hζ ↦ ?_) ?_).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hB₂0.le) (by positivity)))
    · rw [mul_add]
      rcases enorm_rpow_le_of_hasKernelBound hC hq hμ hG (Ne.symm hζ) with ⟨h, h'⟩ | h'
      · refine le_add_right (h'.trans_eq ?_)
        rw [indicator_of_mem (by rwa [mem_ball, dist_comm]), dist_comm z ζ]
      · refine le_add_left (h'.trans_eq ?_)
        rw [sub_self, Real.rpow_zero, one_mul, ENNReal.ofReal_mul (by positivity)]
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_right (h₁ μ hμ z) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity), mul_left_comm, ← Real.rpow_add hz, neg_add_eq_sub]
  · have hz := hμ.massRadius_pos ζ
    refine (lintegral_le_of_le_near_add_far (t := 2 * c) (A := A₂) (w := ζ) hC hq2 (by positivity)
      hA₂.le hz (F := fun z ↦ ENNReal.ofReal
        (massRadius μ z ^ (2 - q - 2) * Real.exp (-(q * phiDist μ ζ z ^ ε))))
      (fun z hζ ↦ ?_) (h₂ μ hμ ζ)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hB₁0.le) (by positivity)))
    rw [mul_add]
    rcases enorm_rpow_le_of_hasKernelBound hC hq hμ hG hζ with ⟨h, h'⟩ | h'
    · refine le_add_right (h'.trans_eq ?_)
      have := (h₃ μ hμ z ζ (by rwa [rhoBall, mem_ball, dist_comm])).2
      rw [indicator_of_mem (by rw [mem_ball]; nlinarith)]
    · refine le_add_left (h'.trans_eq ?_)
      rw [show 2 - q - 2 = -q by ring, phiDist_comm]

/-- **Theorem 8**, first part: the canonical solution operator is never Hilbert–Schmidt, nor in
`S^p` for any `p ≤ 2`. -/
theorem theorem8_not_memSchatten (hφ : IsDoublingWeight φ μ) {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2)
    (T : Lp ℂ 2 (fockMeasure φ) →L[ℂ] Lp ℂ 2 (fockMeasure φ))
    (hT : ∀ f : Lp ℂ 2 (fockMeasure φ), IsCanonicalSolution φ f (T f)) : ¬ MemSchatten p T := by
  intro hS
  refine canonical_fockSpace_not_memSchatten hφ hp hp2 (T ∘L (fockSpace φ).subtypeL)
    (fun f ↦ hT f) ?_
  simpa using hS.comp_comp hp (ContinuousLinearMap.id ℂ _) (fockSpace φ).subtypeL

/-- The application of Theorem 7 in the proof of Theorem 8: if `∫ ρ^{p-2} dm < ∞`, then the integral
operator on `L²(dm)` with a kernel that satisfies the estimates of Theorem 6 is in `S^p`. -/
private theorem exists_memSchatten_of_hasKernelBound {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {C ε p : ℝ} (hC : 0 < C) (hε : 0 < ε) (hp : 2 < p) {G : ℂ → ℂ → ℂ}
    (hG : HasKernelBound μ C ε G)
    (hI : ∫⁻ z, ENNReal.ofReal (massRadius μ z ^ (p - 2)) < ∞) :
    ∃ S : Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ),
      (∀ g : Lp ℂ 2 (volume : Measure ℂ), S g =ᵐ[volume] fun z ↦ ∫ ζ, G z ζ * g ζ) ∧
        MemSchatten p S := by
  have hpq : p.HolderConjugate p.conjExponent := .conjExponent (by linarith)
  set q := p.conjExponent
  have hq : 0 < q := hpq.symm.pos
  have hdiv : p / q = p - 1 := hpq.div_conj_eq_sub_one
  have hq2 : q < 2 := by nlinarith [hpq.mul_eq_add]
  have hexp : (2 - q) * (p / q) = p - 2 := by rw [hdiv]; nlinarith [hpq.mul_eq_add]
  obtain ⟨A, hA, hA'⟩ := lintegral_kernel_rpow_le Cd hC hε hq hq2
  obtain ⟨hr, hcol⟩ := hA' μ hμ G hG
  have key : ∫⁻ z, (ENNReal.ofReal (A * massRadius μ z ^ (2 - q))) ^ (p / q) < ∞ := by
    have e : ∀ z, (ENNReal.ofReal (A * massRadius μ z ^ (2 - q))) ^ (p / q) =
        ENNReal.ofReal (A ^ (p / q)) * ENNReal.ofReal (massRadius μ z ^ (p - 2)) := fun z ↦ by
      have hz := hμ.massRadius_pos z
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by rw [hdiv]; linarith),
        Real.mul_rpow hA.le (by positivity), ← Real.rpow_mul hz.le, hexp,
        ENNReal.ofReal_mul (by positivity)]
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI
  have hpq0 : 0 ≤ p / q := by rw [hdiv]; linarith
  obtain ⟨S, hS, hSp⟩ := theorem7 volume hp.le hpq hG.measurable.aestronglyMeasurable
    ((lintegral_mono fun z ↦ ENNReal.rpow_le_rpow (hr z) hpq0).trans_lt key)
    ((lintegral_mono fun z ↦ by
      simpa using ENNReal.rpow_le_rpow (hcol z) hpq0).trans_lt key)
  exact ⟨S, fun g ↦ (hS g).2, hSp⟩

/-- Conjugation by the unitary operator `f ↦ f e^{-φ}` from `L²(e^{-2φ})` to `L²(dm)`: an integral
operator on `L²(dm)` with kernel `G` that is in `S^p` gives an operator of `L²(e^{-2φ})` in `S^p`
with kernel `e^{φ(z) - φ(ζ)} G(z, ζ)`. -/
private theorem exists_memSchatten_conj_weight (hc : Continuous φ) {p : ℝ} (hp : 0 < p)
    {G : ℂ → ℂ → ℂ} {S : Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ)}
    (hS : ∀ g : Lp ℂ 2 (volume : Measure ℂ), S g =ᵐ[volume] fun z ↦ ∫ ζ, G z ζ * g ζ)
    (hSp : MemSchatten p S) :
    ∃ T : Lp ℂ 2 (fockMeasure φ) →L[ℂ] Lp ℂ 2 (fockMeasure φ),
      (∀ f : Lp ℂ 2 (fockMeasure φ), T f =ᵐ[volume] kernelOp φ G f) ∧ MemSchatten p T := by
  have hwm : AEMeasurable (fun z ↦ Real.exp (-2 * φ z)) volume :=
    (by fun_prop : Continuous fun z ↦ Real.exp (-2 * φ z)).aemeasurable
  have hw : ∀ᵐ z ∂(volume : Measure ℂ), 0 < Real.exp (-2 * φ z) :=
    .of_forall fun _ ↦ Real.exp_pos _
  let U : Lp ℂ 2 (fockMeasure φ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℂ) :=
    TauCeti.weightL2Isometry ℂ volume _ hw hwm
  have hU (f : Lp ℂ 2 (fockMeasure φ)) : U f =ᵐ[volume]
      fun z ↦ √(Real.exp (-2 * φ z)) • f z :=
    TauCeti.coeFn_weightL2Isometry ℂ volume _ hw hwm f
  have hU' (g : Lp ℂ 2 (volume : Measure ℂ)) : U.symm g =ᵐ[volume]
      fun z ↦ (√(Real.exp (-2 * φ z)))⁻¹ • g z :=
    TauCeti.coeFn_weightL2Isometry_symm ℂ volume _ hw hwm g
  have hs (z) : √(Real.exp (-2 * φ z)) = Real.exp (-φ z) := by
    rw [show -2 * φ z = -φ z + -φ z by ring, Real.exp_add,
      Real.sqrt_mul_self (Real.exp_nonneg _)]
  let T : Lp ℂ 2 (fockMeasure φ) →L[ℂ] Lp ℂ 2 (fockMeasure φ) :=
    (U.symm.toContinuousLinearEquiv : _ →L[ℂ] _) ∘L S ∘L
      (U.toContinuousLinearEquiv : _ →L[ℂ] _)
  refine ⟨T, fun f ↦ ?_, hSp.comp_comp hp _ _⟩
  filter_upwards [hU' (S (U f)), hS (U f)] with z h1 h2
  change U.symm (S (U f)) z = _
  rw [h1, h2, hs, kernelOp, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [hU f] with ζ h3
  rw [h3, hs]
  have e : Real.exp (φ z - φ ζ) = (Real.exp (-φ z))⁻¹ * Real.exp (-φ ζ) := by
    rw [← Real.exp_neg, ← Real.exp_add]; ring_nf
  rw [Complex.real_smul, Complex.real_smul, e, Complex.ofReal_mul]
  simp only [mul_assoc, mul_left_comm, mul_comm]

/-- **Theorem 8**: for `p > 2` the canonical solution operator is a bounded operator of
`L²(e^{-2φ})` that belongs to `S^p` if and only if `∫ ρ^{p-2} dm < ∞`. -/
theorem theorem8 (hφ : IsDoublingWeight φ μ) {p : ℝ} (hp : 2 < p) :
    (∃ T : Lp ℂ 2 (fockMeasure φ) →L[ℂ] Lp ℂ 2 (fockMeasure φ),
        (∀ f : Lp ℂ 2 (fockMeasure φ), IsCanonicalSolution φ f (T f)) ∧ MemSchatten p T) ↔
      ∫⁻ z, ENNReal.ofReal (massRadius μ z ^ (p - 2)) < ∞ := by
  constructor
  · rintro ⟨T, hT, hS⟩
    exact (canonical_fockSpace_memSchatten_iff hφ hp).1 ⟨T ∘L (fockSpace φ).subtypeL,
      fun f ↦ hT f, by
        simpa using hS.comp_comp (by linarith) (ContinuousLinearMap.id ℂ _) (fockSpace φ).subtypeL⟩
  intro hI
  obtain ⟨Cd, hd⟩ := hφ.doubling
  have hμ := hφ.isDoublingMeasure hd
  have hc := hφ.continuous
  obtain ⟨C, ε, hC, hε, h⟩ := theorem1_2 Cd
  obtain ⟨G', G, _, hG, h'⟩ := h φ μ hφ hd
  obtain ⟨S, hS, hSp⟩ := exists_memSchatten_of_hasKernelBound hμ hC hε hp hG hI
  obtain ⟨T, hTk, hTp⟩ := exists_memSchatten_conj_weight hc (by linarith) hS hSp
  refine ⟨T, fun f ↦ ?_, hTp⟩
  have hm (u : Lp ℂ 2 (fockMeasure φ)) :
      MemLp (fun z ↦ u z * (Real.exp (-φ z) : ℂ)) 2 volume :=
    (memLp_fockMeasure_iff hc).1 (Lp.memLp u)
  obtain ⟨-, -, -, hk, hcan⟩ := h' f (isAdmissible_of_memLp one_le_two (hm f))
  refine (hcan ⟨_, hk, (memLp_congr_ae ?_).1 (hm (T f))⟩).congr_ae .rfl (hTk f).symm
  filter_upwards [hTk f] with z hz
  rw [hz]

end FockHankel
