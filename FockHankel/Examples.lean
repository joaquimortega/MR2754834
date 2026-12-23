/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHankel.CanonicalOperator
import MarcoMassanedaOrtega.Examples
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# The weights `|z|^m`

For `φ(z) = |z|^m`, `m > 0`, Theorem 5 gives the condition that the introduction of the paper
quotes: the Hankel operator with symbol `ḡ` is in `S^p`, `p > 2`, if and only if `g` is a polynomial
of degree smaller than `m(p-2)/(2p)`.

Here `ρ(z) ≃ (1 + |z|)^{1 - m/2}`. A bounded Hankel operator has a polynomial symbol, and for a
polynomial the integral of Theorem 5 is finite exactly when a power of `|z|` is integrable at
infinity.

Reference: O. Constantin and J. Ortega-Cerdà, *Some spectral properties of the canonical solution
operator to `∂̄` on weighted Fock spaces*, J. Math. Anal. Appl. **377** (2011), 353–361,
introduction.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

@[expose] public noncomputable section

namespace FockHankel

/-- A polynomial grows like its leading monomial: two-sided bounds outside a disc. -/
private theorem exists_norm_eval_bounds {Q : Polynomial ℂ} (hQ : Q ≠ 0) :
    ∃ a b R : ℝ, 0 < a ∧ 0 < b ∧ 1 ≤ R ∧ ∀ z : ℂ, R < ‖z‖ →
      a * ‖z‖ ^ (Q.natDegree : ℝ) ≤ ‖Q.eval z‖ ∧ ‖Q.eval z‖ ≤ b * ‖z‖ ^ (Q.natDegree : ℝ) := by
  have h := Q.isEquivalent_cobounded_leading_monomial
  obtain ⟨b, hb, h1⟩ := h.isBigO.exists_pos
  obtain ⟨c, hc, h2⟩ := h.isBigO_symm.exists_pos
  obtain ⟨R, -, hR⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1
    (h1.bound.and h2.bound)
  have hl : 0 < ‖Q.leadingCoeff‖ := norm_pos_iff.2 (Polynomial.leadingCoeff_ne_zero.2 hQ)
  refine ⟨‖Q.leadingCoeff‖ / c, b * ‖Q.leadingCoeff‖, max R 1, by positivity, by positivity,
    le_max_right _ _, fun z hz ↦ ?_⟩
  obtain ⟨u, v⟩ := hR (x := z) (by
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
    exact (le_max_left _ _).trans_lt hz)
  rw [norm_mul, norm_pow] at u v
  rw [Real.rpow_natCast]
  refine ⟨?_, by rwa [mul_assoc]⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hc, mul_comm ‖Q.eval z‖]
  exact v

/-- If `F` is continuous and comparable to `|z|^s` at infinity, then it is integrable on the plane
if and only if `s < -2`. -/
private theorem integrable_iff_of_rpow_bounds {F : ℂ → ℝ} (hF : Continuous F) {a b R s : ℝ}
    (ha : 0 < a) (hR : 0 < R)
    (h : ∀ z : ℂ, R < ‖z‖ → a * ‖z‖ ^ s ≤ F z ∧ F z ≤ b * ‖z‖ ^ s) :
    Integrable F ↔ s < -2 := by
  have hm : MeasurableSet (closedBall (0 : ℂ) R)ᶜ := measurableSet_closedBall.compl
  have e : Integrable F ↔ IntegrableOn F (closedBall (0 : ℂ) R)ᶜ := by
    refine ⟨fun hi ↦ hi.integrableOn, fun hi ↦ ?_⟩
    rw [← integrableOn_univ, ← union_compl_self (closedBall (0 : ℂ) R)]
    exact (hF.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).union hi
  have e' := TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := ℂ) (mu := volume) (s := s) hR
  rw [Complex.finrank_real_complex, Nat.cast_ofNat] at e'
  have hpow : AEStronglyMeasurable (fun z : ℂ ↦ ‖z‖ ^ s)
      (volume.restrict (closedBall (0 : ℂ) R)ᶜ) :=
    (continuous_norm.measurable.pow_const s).aestronglyMeasurable
  have hz : ∀ z ∈ (closedBall (0 : ℂ) R)ᶜ, R < ‖z‖ := fun z hz ↦ by
    rwa [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
  rw [e, ← e']
  constructor
  · intro hi
    refine (hi.const_mul a⁻¹).mono' hpow ((ae_restrict_iff' hm).2 (.of_forall fun z hz' ↦ ?_))
    rw [Real.norm_of_nonneg (by positivity), le_inv_mul_iff₀ ha]
    exact (h z (hz z hz')).1
  · intro hi
    refine (hi.const_mul b).mono' hF.aestronglyMeasurable
      ((ae_restrict_iff' hm).2 (.of_forall fun z hz' ↦ ?_))
    have h' := h z (hz z hz')
    rw [Real.norm_of_nonneg ((by positivity : 0 ≤ a * ‖z‖ ^ s).trans h'.1)]
    exact h'.2

/-- If `ρ ≃ (1 + |z|)^t` and `Q ≠ 0` is a polynomial of degree `d`, then `|Q|^p ρ^r` is comparable
to `|z|^{dp + tr}` at infinity, for `p, r ≥ 0`. -/
private theorem exists_norm_eval_rpow_mul_rpow_bounds {Q : Polynomial ℂ} (hQ : Q ≠ 0)
    {A t p r : ℝ} (hA : 0 < A) (hp : 0 ≤ p) (hr : 0 ≤ r) {ρ : ℂ → ℝ}
    (hb : ∀ z, A⁻¹ * (1 + ‖z‖) ^ t ≤ ρ z ∧ ρ z ≤ A * (1 + ‖z‖) ^ t) :
    ∃ a b R : ℝ, 0 < a ∧ 0 < R ∧ ∀ z : ℂ, R < ‖z‖ →
      a * ‖z‖ ^ (Q.natDegree * p + t * r) ≤ ‖Q.eval z‖ ^ p * ρ z ^ r ∧
        ‖Q.eval z‖ ^ p * ρ z ^ r ≤ b * ‖z‖ ^ (Q.natDegree * p + t * r) := by
  obtain ⟨a, b, R, ha, hb', hR, hQb⟩ := exists_norm_eval_bounds hQ
  set k : ℝ := (1 / 4) ^ |t|
  set K : ℝ := 4 ^ |t|
  have : 0 < k := Real.rpow_pos_of_pos (by norm_num) _
  have : 0 < K := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨a ^ p * (A⁻¹ * k) ^ r, b ^ p * (A * K) ^ r, R, by positivity, by positivity,
    fun z hz ↦ ?_⟩
  have hz1 : 1 ≤ ‖z‖ := hR.trans hz.le
  have hz0 : 0 < ‖z‖ := by linarith
  obtain ⟨q1, q2⟩ := hQb z hz
  obtain ⟨c1, c2⟩ := MMO.ExMeasure.rpow_comparable (x := 1 + ‖z‖) hz0 (by linarith)
    (by linarith) t
  have r1 : A⁻¹ * k * ‖z‖ ^ t ≤ ρ z := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left c1 (by positivity)).trans (hb z).1
  have r2 : ρ z ≤ A * K * ‖z‖ ^ t := by
    rw [mul_assoc]
    exact (hb z).2.trans (mul_le_mul_of_nonneg_left c2 hA.le)
  have hρ0 : 0 ≤ ρ z := (by positivity : 0 ≤ A⁻¹ * k * ‖z‖ ^ t).trans r1
  have esplit : ∀ c d : ℝ, 0 ≤ c → 0 ≤ d →
      (c * ‖z‖ ^ (Q.natDegree : ℝ)) ^ p * (d * ‖z‖ ^ t) ^ r =
        c ^ p * d ^ r * ‖z‖ ^ (Q.natDegree * p + t * r) := fun c d hc hd ↦ by
    rw [Real.mul_rpow hc (by positivity), Real.mul_rpow hd (by positivity),
      ← Real.rpow_mul hz0.le, ← Real.rpow_mul hz0.le, Real.rpow_add hz0]
    ring
  constructor
  · rw [← esplit a (A⁻¹ * k) ha.le (by positivity)]
    exact mul_le_mul (Real.rpow_le_rpow (by positivity) q1 hp)
      (Real.rpow_le_rpow (by positivity) r1 hr) (by positivity) (by positivity)
  · rw [← esplit b (A * K) hb'.le (by positivity)]
    exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) q2 hp)
      (Real.rpow_le_rpow hρ0 r2 hr) (by positivity) (by positivity)

/-- The condition of Theorem 5 for a polynomial symbol and a radius `ρ ≃ (1 + |z|)^{1 - m/2}`. -/
private theorem lintegral_polynomial_lt_top_iff {m p A : ℝ} (hm : 0 < m) (hp : 2 < p) (hA : 0 < A)
    {ρ : ℂ → ℝ} (hρ : Continuous ρ) (hρ0 : ∀ z, 0 < ρ z)
    (hb : ∀ z, A⁻¹ * (1 + ‖z‖) ^ (1 - m / 2) ≤ ρ z ∧ ρ z ≤ A * (1 + ‖z‖) ^ (1 - m / 2))
    (P : Polynomial ℂ) :
    ∫⁻ z, ENNReal.ofReal ((‖P.derivative.eval z‖ * ρ z) ^ p / ρ z ^ 2) < ∞ ↔
      (P.natDegree : ℝ) < m * (p - 2) / (2 * p) := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 ≤ p - 2 := by linarith
  have e : ∀ z, (‖P.derivative.eval z‖ * ρ z) ^ p / ρ z ^ 2 =
      ‖P.derivative.eval z‖ ^ p * ρ z ^ (p - 2) := fun z ↦ by
    rw [Real.mul_rpow (norm_nonneg _) (hρ0 z).le, Real.rpow_sub (hρ0 z), Real.rpow_two,
      mul_div_assoc]
  simp only [e]
  rcases Nat.eq_zero_or_pos P.natDegree with hd | hd
  · rw [Polynomial.derivative_of_natDegree_zero hd, hd, Nat.cast_zero]
    simp only [Polynomial.eval_zero, norm_zero, Real.zero_rpow hp0.ne', zero_mul,
      ENNReal.ofReal_zero, lintegral_zero, ENNReal.zero_lt_top, true_iff]
    exact div_pos (mul_pos hm (by linarith)) (by positivity)
  set Q := P.derivative with hQdef
  have hQ : Q ≠ 0 := fun h ↦ hd.ne' (Polynomial.derivative_eq_zero.1 h)
  have hQd : (Q.natDegree : ℝ) = P.natDegree - 1 := by
    rw [hQdef, Polynomial.natDegree_derivative, Nat.cast_pred hd]
  set F : ℂ → ℝ := fun z ↦ ‖Q.eval z‖ ^ p * ρ z ^ (p - 2)
  have hFc : Continuous F :=
    (Q.continuous.norm.rpow_const fun _ ↦ .inr hp0.le).mul (hρ.rpow_const fun _ ↦ .inr hp2)
  have hF0 : ∀ z, 0 ≤ F z := fun z ↦
    mul_nonneg (by positivity) (Real.rpow_nonneg (hρ0 z).le _)
  obtain ⟨a, b, R, ha, hR, hbounds⟩ :=
    exists_norm_eval_rpow_mul_rpow_bounds hQ hA hp0.le hp2 hb
  rw [lt_top_iff_ne_top, lintegral_ofReal_ne_top_iff_integrable hFc.aestronglyMeasurable
      (.of_forall hF0), integrable_iff_of_rpow_bounds hFc ha hR hbounds, hQd,
    lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- For `φ(z) = |z|^m`, `m > 0`, and `p > 2`, the Hankel operator with symbol `ḡ` is in `S^p` if and
only if `g` is a polynomial of degree smaller than `m(p-2)/(2p)`. -/
theorem memSchatten_hankel_rpow_iff {m p : ℝ} (hm : 0 < m) (hp : 2 < p) {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) :
    (∃ T : fockSpace (fun z ↦ ‖z‖ ^ m) →L[ℂ] Lp ℂ 2 (fockMeasure fun z ↦ ‖z‖ ^ m),
        IsHankelOperator (fun z ↦ ‖z‖ ^ m) g T ∧ MemSchatten p T) ↔
      ∃ P : Polynomial ℂ, (∀ z, g z = P.eval z) ∧ (P.natDegree : ℝ) < m * (p - 2) / (2 * p) := by
  obtain ⟨hφ, A, hA, hb⟩ := example_rpow hm
  obtain ⟨Cd, hd⟩ := hφ.doubling
  have hμ := hφ.isDoublingMeasure hd
  have key : ∀ P : Polynomial ℂ, (∀ z, g z = P.eval z) →
      ((∃ T : fockSpace (fun z ↦ ‖z‖ ^ m) →L[ℂ] Lp ℂ 2 (fockMeasure fun z ↦ ‖z‖ ^ m),
          IsHankelOperator (fun z ↦ ‖z‖ ^ m) g T ∧ MemSchatten p T) ↔
        (P.natDegree : ℝ) < m * (p - 2) / (2 * p)) := fun P hP ↦ by
    have hdg : ∀ z, deriv g z = P.derivative.eval z := fun z ↦ by
      rw [show g = fun z ↦ P.eval z from funext hP, P.deriv]
    rw [theorem5 hφ hg hp]
    simp only [hdg]
    exact lintegral_polynomial_lt_top_iff hm hp hA (AnalysisToolkit.continuous_massRadius _)
      hμ.massRadius_pos hb P
  constructor
  · intro h
    have ⟨_, hT, _⟩ := h
    obtain ⟨P, hP⟩ := hT.exists_polynomial hφ hg
    exact ⟨P, hP, (key P hP).1 h⟩
  · rintro ⟨P, hP, hdeg⟩
    exact (key P hP).2 hdeg

end FockHankel
