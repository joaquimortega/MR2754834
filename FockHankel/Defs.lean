/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import WeightedFock.Defs
public import WeightedFock.SolutionKernel
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bergman.Kernel

/-!
# Hankel operators on the weighted Fock space and Schatten classes: definitions

Definitions of O. Constantin and J. Ortega-Cerdà, *Some spectral properties of the canonical
solution operator to `∂̄` on weighted Fock spaces*, J. Math. Anal. Appl. **377** (2011), 353–361.

The weight is a pair `(φ, μ)` with `MMO.IsDoublingWeight φ μ`: `φ` is continuous and subharmonic,
`Δφ = μ` in the sense of distributions and `μ` is a nonzero doubling measure. The radius `ρ(z)`,
with `μ(D(z, ρ(z))) = 1`, is `AnalysisToolkit.massRadius μ z`. The space `L²(e^{-2φ})` is `Lp ℂ 2
(WeightedFock.fockMeasure φ)`; the Bergman kernel is given by `WeightedFock.IsBergmanKernel`, the
normalized kernel `k_λ` is `WeightedFock.normKernel K λ`, and the canonical solution of `∂̄u = f`
is given by `WeightedFock.IsCanonicalSolution`. -/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

@[expose] public noncomputable section

namespace FockHankel

/-- The Fock space `F²_φ` as a subspace of `L²(e^{-2φ})`: the classes of the entire functions. -/
def fockSpace (φ : ℂ → ℝ) : Submodule ℂ (Lp ℂ 2 (fockMeasure φ)) where
  carrier := {f | ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ f =ᵐ[fockMeasure φ] h}
  zero_mem' := ⟨0, differentiable_const 0, Lp.coeFn_zero ℂ 2 _⟩
  add_mem' := fun ⟨h, hh, hf⟩ ⟨k, hk, hg⟩ ↦
    ⟨h + k, hh.add hk, (Lp.coeFn_add _ _).trans (hf.add hg)⟩
  smul_mem' := fun c _ ⟨h, hh, hf⟩ ↦
    ⟨c • h, hh.const_smul c, (Lp.coeFn_smul c _).trans (hf.const_smul c)⟩

/-- The symbols of Section 3: entire functions `g` with `ḡ k_λ ∈ L²(e^{-2φ})` for all `λ`. -/
structure IsSymbol (φ : ℂ → ℝ) (g : ℂ → ℂ) : Prop where
  differentiable : Differentiable ℂ g
  memLp : ∀ K, IsBergmanKernel φ K → ∀ w,
    MemLp (fun z ↦ conj (g z) * normKernel K w z) 2 (fockMeasure φ)

/-- `u = (I - P)(ḡ f)`, where `P` is the orthogonal projection of `L²(e^{-2φ})` onto `F²_φ`: `u` is
orthogonal to `F²_φ` and `ḡ f - u` belongs to `F²_φ`. -/
def IsHankelValue (φ : ℂ → ℝ) (g : ℂ → ℂ) (f u : Lp ℂ 2 (fockMeasure φ)) : Prop :=
  u ∈ (fockSpace φ)ᗮ ∧
    ∃ h ∈ fockSpace φ, u =ᵐ[fockMeasure φ] fun z ↦ conj (g z) * f z - h z

/-- The bounded operator `T : F²_φ → L²(e^{-2φ})` extends the Hankel operator with symbol `ḡ`, which
is defined on the span of the normalized kernels `k_λ` by `H f = (I - P)(ḡ f)`. -/
def IsHankelOperator (φ : ℂ → ℝ) (g : ℂ → ℂ)
    (T : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ)) : Prop :=
  ∀ K, IsBergmanKernel φ K → ∀ (w : ℂ) (k : fockSpace φ),
    (k : Lp ℂ 2 (fockMeasure φ)) =ᵐ[fockMeasure φ] normKernel K w → IsHankelValue φ g k (T k)

/-- The operator `T` between Hilbert spaces belongs to the Schatten class `S^p`: the `p`-th powers
of its singular numbers `s_n(T) = inf {‖T - R‖ : rank R ≤ n}` are summable. For `p > 0` this says,
by `memSchatten_iff_eigenvalues`, that `T` is compact and that the eigenvalues of `(T* T)^{1/2}` are
in `ℓ^p`. -/
def MemSchatten (p : ℝ) {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (T : E →L[ℂ] F) : Prop :=
  Summable fun n ↦ (T.singularValue n : ℝ) ^ p

/-- The `p`-th power of the norm of the space `L^p(L^q)`:
`∫ (∫ |G(x, y)|^q dν(y))^{p/q} dμ(x)`. -/
def mixedNormPow {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X)
    (ν : Measure Y) (p q : ℝ) (G : X → Y → ℂ) : ℝ≥0∞ :=
  ∫⁻ x, (∫⁻ y, ‖G x y‖ₑ ^ q ∂ν) ^ (p / q) ∂μ

/-- The size at `z` of the Bergman metric of `F²_φ`, `B(∂/∂z, z)`:
`sup {|f'(z)| : f ∈ F²_φ, f(z) = 0, ‖f‖ = 1} / √K(z, z)`. -/
def bergmanMetric (φ : ℂ → ℝ) (K : ℂ → ℂ → ℂ) (z : ℂ) : ℝ :=
  sSup {t : ℝ | ∃ f, MemFock φ 2 f ∧ f z = 0 ∧
    eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) 2 volume = 1 ∧ ‖deriv f z‖ = t} /
      Real.sqrt ‖K z z‖

end FockHankel
