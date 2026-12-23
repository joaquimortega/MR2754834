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
  sorry

/-- `F²_φ` is a Hilbert space. -/
theorem completeSpace_fockSpace (hφ : IsDoublingWeight φ μ) : CompleteSpace (fockSpace φ) := by
  sorry

/-- The normalized reproducing kernel `k_w` as an element of `F²_φ`. -/
def kernelVec (hφ : IsDoublingWeight φ μ) (hK : IsBergmanKernel φ K) (w : ℂ) : fockSpace φ :=
  ⟨((memFock_two_iff hφ.continuous).1 (memFock_normKernel hφ hK w).1).2.toLp _,
    normKernel K w, (memFock_normKernel hφ hK w).1.1, MemLp.coeFn_toLp _⟩

/-- `kernelVec` is the class of `k_w`. -/
theorem coeFn_kernelVec (hφ : IsDoublingWeight φ μ) (hK : IsBergmanKernel φ K) (w : ℂ) :
    (kernelVec hφ hK w : Lp ℂ 2 (fockMeasure φ)) =ᵐ[fockMeasure φ] normKernel K w := by
  sorry

/-- `k_w` is a unit vector. -/
theorem norm_kernelVec (hφ : IsDoublingWeight φ μ) (hK : IsBergmanKernel φ K) (w : ℂ) :
    ‖kernelVec hφ hK w‖ = 1 := by
  sorry

/-- The reproducing formula: `⟨f, k_w⟩ = f(w) / √K(w, w)`. -/
theorem inner_kernelVec (hφ : IsDoublingWeight φ μ) (hK : IsBergmanKernel φ K) (w : ℂ)
    {f : fockSpace φ} {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    (hf : (f : Lp ℂ 2 (fockMeasure φ)) =ᵐ[fockMeasure φ] h) :
    ⟪kernelVec hφ hK w, f⟫_ℂ = h w / (Real.sqrt ‖K w w‖ : ℂ) := by
  sorry

/-- The span of the normalized kernels is dense in `F²_φ`. -/
theorem dense_span_kernelVec (hφ : IsDoublingWeight φ μ) (hK : IsBergmanKernel φ K) :
    Dense (Submodule.span ℂ (range (kernelVec hφ hK)) : Set (fockSpace φ)) := by
  sorry

/-- The span of the normalized kernels `k_w` is dense in `F²_φ`. -/
theorem dense_span_normKernel (hφ : IsDoublingWeight φ μ) (hK : IsBergmanKernel φ K) :
    Dense (Submodule.span ℂ {k : fockSpace φ | ∃ w,
      (k : Lp ℂ 2 (fockMeasure φ)) =ᵐ[fockMeasure φ] normKernel K w} : Set (fockSpace φ)) := by
  sorry

/-- Polynomials are symbols. -/
theorem isSymbol_polynomial (hφ : IsDoublingWeight φ μ) (P : Polynomial ℂ) :
    IsSymbol φ fun z ↦ P.eval z := by
  sorry

/-- The symbol of a bounded Hankel operator satisfies the assumption of Section 3. -/
theorem IsHankelOperator.isSymbol (hφ : IsDoublingWeight φ μ) (hg : Differentiable ℂ g)
    {T : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ)} (hT : IsHankelOperator φ g T) :
    IsSymbol φ g := by
  sorry

/-- `IsHankelValue φ g f u` says that `u = (I - P)(ḡ f)`, where `P` is the orthogonal projection of
`L²(e^{-2φ})` onto `F²_φ`. -/
theorem isHankelValue_iff (hφ : IsDoublingWeight φ μ) {f u : Lp ℂ 2 (fockMeasure φ)}
    (hf : MemLp (fun z ↦ conj (g z) * f z) 2 (fockMeasure φ)) :
    IsHankelValue φ g f u ↔
      haveI := completeSpace_fockSpace hφ
      u = hf.toLp - (fockSpace φ).starProjection hf.toLp := by
  sorry

/-- The formula **(5)** for every symbol, without boundedness of the operator:
`(ḡ - conj g(w)) k_w = (I - P)(ḡ k_w)`. -/
theorem isHankelValue_normKernel (hφ : IsDoublingWeight φ μ) (hK : IsBergmanKernel φ K)
    (hg : IsSymbol φ g) (w : ℂ) {k u : Lp ℂ 2 (fockMeasure φ)}
    (hk : k =ᵐ[fockMeasure φ] normKernel K w)
    (hu : u =ᵐ[fockMeasure φ] fun z ↦ (conj (g z) - conj (g w)) * normKernel K w z) :
    IsHankelValue φ g k u := by
  sorry

/-- The formula **(5)** for a bounded extension `T`: `T k_λ(z) = (conj g(z) - conj g(λ)) k_λ(z)`. -/
theorem IsHankelOperator.apply_normKernel (hφ : IsDoublingWeight φ μ) (hK : IsBergmanKernel φ K)
    (hg : Differentiable ℂ g) {T : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ)}
    (hT : IsHankelOperator φ g T) (w : ℂ) {k : fockSpace φ}
    (hk : (k : Lp ℂ 2 (fockMeasure φ)) =ᵐ[fockMeasure φ] normKernel K w) :
    T k =ᵐ[fockMeasure φ] fun z ↦ (conj (g z) - conj (g w)) * normKernel K w z := by
  sorry

/-- The extension of the Hankel operator to a bounded operator is unique. -/
theorem IsHankelOperator.unique (hφ : IsDoublingWeight φ μ) (hg : Differentiable ℂ g)
    {T T' : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ)} (hT : IsHankelOperator φ g T)
    (hT' : IsHankelOperator φ g T') : T = T' := by
  sorry

/-- **The formula (4)**, for one function and without boundedness of the operators: if `f ∈ F²_φ`
and `ḡ f ∈ L²(e^{-2φ})`, then `(I - P)(ḡ f)` is the canonical solution of `∂̄u = conj(g') f`. For
`g(z) = z` this is `N f = (I - P)(z̄ f)`. -/
theorem isCanonicalSolution_iff_isHankelValue (hφ : IsDoublingWeight φ μ)
    (hg : Differentiable ℂ g) (f : fockSpace φ)
    (hf : MemLp (fun z ↦ conj (g z) * (f : Lp ℂ 2 (fockMeasure φ)) z) 2 (fockMeasure φ))
    (u : Lp ℂ 2 (fockMeasure φ)) :
    IsCanonicalSolution φ (fun z ↦ conj (deriv g z) * (f : Lp ℂ 2 (fockMeasure φ)) z) u ↔
      IsHankelValue φ g f u := by
  sorry

/-- The remark after (4): `z̄ f ∈ L²(e^{-2φ})` does not hold for all `f ∈ F²_φ`. -/
theorem exists_not_memLp_conj_mul (hφ : IsDoublingWeight φ μ) :
    ∃ f : fockSpace φ,
      ¬ MemLp (fun z ↦ conj z * (f : Lp ℂ 2 (fockMeasure φ)) z) 2 (fockMeasure φ) := by
  sorry

/-- Let `g` be a symbol. A bounded operator `T` on `F²_φ` extends the Hankel operator with symbol
`ḡ` if and only if, for all `f ∈ F²_φ`, `T f` is the solution of `∂̄u = conj(g') f` of minimal norm
in `L²(e^{-2φ})`. -/
theorem isHankelOperator_iff_isCanonicalSolution (hφ : IsDoublingWeight φ μ)
    (hg : IsSymbol φ g) (T : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ)) :
    IsHankelOperator φ g T ↔
      ∀ f : fockSpace φ, IsCanonicalSolution φ (fun z ↦ conj (deriv g z) *
        (f : Lp ℂ 2 (fockMeasure φ)) z) (T f) := by
  sorry

/-- **The observation (4)** at the beginning of Section 3: on `F²_φ` the canonical solution operator
is the Hankel operator with symbol `z̄`. -/
theorem isHankelOperator_id_iff (hφ : IsDoublingWeight φ μ)
    (T : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ)) :
    IsHankelOperator φ (fun z ↦ z) T ↔
      ∀ f : fockSpace φ, IsCanonicalSolution φ (f : Lp ℂ 2 (fockMeasure φ)) (T f) := by
  sorry

/-- The bounded extension satisfies `T f = (I - P)(ḡ f)` for every `f ∈ F²_φ` with
`ḡ f ∈ L²(e^{-2φ})`, not only on the span of the kernels. -/
theorem IsHankelOperator.isHankelValue (hφ : IsDoublingWeight φ μ) (hg : Differentiable ℂ g)
    {T : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ)} (hT : IsHankelOperator φ g T) (f : fockSpace φ)
    (hf : MemLp (fun z ↦ conj (g z) * (f : Lp ℂ 2 (fockMeasure φ)) z) 2 (fockMeasure φ)) :
    IsHankelValue φ g f (T f) := by
  sorry

end FockHankel
