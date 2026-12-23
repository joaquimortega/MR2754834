# Referee rv1: M1–M4 (Preliminaries, Hankel, Boundedness, Compactness)

Compared with the printed paper (pages 354–357 read in the PDF) and the TeX source. `FockHankel.Compactness` builds, with only `sorry` warnings.

| Module | Verdict |
|---|---|
| Defs (part used here) | accept |
| M1 `Preliminaries` | accept after removing one unused hypothesis (1); blueprint pointers to correct (3, 4) |
| M2 `Hankel` | accept after adding (4) and (5) without boundedness (12); one more short addition recommended (5) |
| M3 `Boundedness` | accept; proof notes to complete (7, 8, 9) |
| M4 `Compactness` | accept after removing one unused hypothesis (2) |

No blocker. No statement of M1–M4 was found false.
"Checked in Lean" below means that a scratch file compiled without error or `sorry` of its own; "by hand" means a pencil proof only.

## Majors (cheap, but to be done before freezing)
For 1 and 2: `GUIDE_impl` tells the implementer to stop on an unused hypothesis.

**1. `lemma2` (M1), major: `hr : 0 < r` is unused.** For `r ≤ 0` the disc is empty, and the proof with `max r 1` never uses `hr`. Checked in Lean.
Fix: `theorem lemma2 (Cd : ℝ≥0) (r : ℝ) :` with the same conclusion. (Callers then pass `r`, not `hr`.)

**2. `isCompactOperator_of_bounded_support` (M4), major: `hm : Measurable m` is unused.** By hand: `hM` says that `M f = m f` a.e., and `M f` is measurable because it is in `Lp`.
So `‖M f_j - M f_k‖ₑ ≤ B sup_{|z|≤R} |f_j - f_k|` a.e. on the disc and `= 0` off it, which is all the proof uses.
Fix: delete `(hm : Measurable m)`. (`exists_isMulOperator` does need its `hm`; in `isCompactOperator_of_tendsto_zero` continuity gives the bound of `m` and the measurability of the truncation.)

**12. (4) and (5) are stated only for a bounded extension `T` (M2), major (faithfulness).** The paper proves (5) for every symbol `g`, before any boundedness, and states (4) for every `f ∈ F²_φ` with `z̄f ∈ L²`. In Lean, `IsHankelOperator.apply_normKernel` and `isHankelOperator_id_iff` take a bounded `T`; when `|g'|ρ` is unbounded no such `T` exists and they say nothing. The Lean statements are true, only weaker than the paper.
Fix: add to `Hankel.lean` (both typecheck, with `sorry`; true by hand)
```lean
/-- The formula **(5)** for every symbol, without boundedness: `(ḡ - conj g(w)) k_w = (I - P)(ḡ k_w)`. -/
theorem isHankelValue_normKernel (hφ : IsDoublingWeight φ μ) (hK : IsBergmanKernel φ K)
    (hg : IsSymbol φ g) (w : ℂ) {k u : Lp ℂ 2 (fockMeasure φ)}
    (hk : k =ᵐ[fockMeasure φ] normKernel K w)
    (hu : u =ᵐ[fockMeasure φ] fun z ↦ (conj (g z) - conj (g w)) * normKernel K w z) :
    IsHankelValue φ g k u

/-- The formula **(4)** for an entire function `g`; the paper has `g(z) = z`. If `ḡ f ∈ L²(e^{-2φ})`,
then `(I - P)(ḡ f)` is the canonical solution of `∂̄u = conj(g') f`. -/
theorem isHankelValue_iff_isCanonicalSolution (hφ : IsDoublingWeight φ μ)
    (hg : Differentiable ℂ g) (f : fockSpace φ) {u : Lp ℂ 2 (fockMeasure φ)}
    (hf : MemLp (fun z ↦ conj (g z) * (f : Lp ℂ 2 (fockMeasure φ)) z) 2 (fockMeasure φ)) :
    IsHankelValue φ g f u ↔ IsCanonicalSolution φ
      (fun z ↦ conj (deriv g z) * (f : Lp ℂ 2 (fockMeasure φ)) z) u
```
The blueprint already contains the proofs: the claim `v ⟂ F²` uses only that `g` is a symbol, and the argument of (⇐) uses only `ḡf ∈ L²`. `apply_normKernel`, `IsHankelOperator.isHankelValue` and (⇐) then become short corollaries.

## Minors: M1

**3. Blueprint, `lemma1`, `massRadius_growth`, `lemma2`, `lemma3`, `lemma4`: wrong or missing pointers.** The numbering is shifted: `MMO.lemma2` is **Lemma 3** of this paper, so "lemma2. In `MarcoMassanedaOrtega/Doubling`" leads to the wrong lemma. All these statements are corollaries of proved results, a few lines each (checked in Lean, except the near half of `lemma4`, read only).
Fix, replace the notes by:
- `lemma1`: `MMO.lemma1` (it has `r' ≤ r`). `massRadius_growth`: `MMO.remark1_five`, with `1/‖z‖^γ = ‖z‖^(-γ)`.
- `lemma2`: `MMO.corollary3` with radius `max r 1`, constant `A (max r 1)^γ`. `lemma3`: `MMO.lemma2`.
- `lemma4`: `lemma2_6_near Cd r`; `lemma2_6_far` has the strict inequality `r ρ(z) < |z-ζ|`, so apply it with `r/2`; take the maximum of the two constants.
- Write `MMO.` explicitly: inside `namespace FockHankel` the names `lemma1`, `lemma2` are the new ones.

**4. Blueprint, `norm_deriv_le_of_eq_zero`: the cited lemma is not enough.** `IsSubharmonicWeight.exists_differentiableOn_re_approx` assumes a bound of the logarithmic potential, and the note does not say where a bound uniform in `Cd` comes from. The uniform statement is `MMO.lemma13_holomorphic Cd 1`. With it the written proof is complete.
Shorter: apply `WeightedFock.lemma2_8c Cd one_pos (r := 1/2)` to the entire function `F = dslope f z`, with `F(z) = f'(z)` (this step checked in Lean). On the annulus `|ζ-z| ≥ ρ(z)/2` we have `|F| ≤ 2|f|/ρ(z)`, so `|f'(z)|² e^{-2φ(z)} ≤ (C/ρ²)(4/ρ²)‖f‖²`.
Fix: replace the note by this argument, or at least cite `MMO.lemma13_holomorphic`. Also, in `lemma6` the reference to `lemma2` is not needed: `proposition2_10` at `z` and at `ζ` suffices.

## Minors: M2

**5. Missing lemma: uniqueness of the bounded extension.** Theorems 3, 4, 5 are stated as `∃ T, IsHankelOperator φ g T ∧ …`. This means "the extension is compact" only because `T` is unique, which is stated nowhere. Fix: add at the end of `Hankel.lean` (checked in Lean from the other statements of M2)
```lean
/-- The bounded extension of the Hankel operator is unique. -/
theorem IsHankelOperator.unique (hφ : IsDoublingWeight φ μ) (hg : Differentiable ℂ g)
    {T T' : fockSpace φ →L[ℂ] Lp ℂ 2 (fockMeasure φ)}
    (hT : IsHankelOperator φ g T) (hT' : IsHankelOperator φ g T') : T = T' := by
  obtain ⟨K, hK, -⟩ := existsUnique_isBergmanKernel hφ.continuous
  refine ContinuousLinearMap.ext_on (dense_span_kernelVec hφ hK) ?_
  rintro _ ⟨w, rfl⟩
  exact Lp.ext ((hT.apply_normKernel hφ hK hg w (coeFn_kernelVec hφ hK w)).trans
    (hT'.apply_normKernel hφ hK hg w (coeFn_kernelVec hφ hK w)).symm)
```

**6. `isHankelOperator_iff_isCanonicalSolution`: `IsSymbol` could be `Differentiable ℂ g`** (by hand; optional). If `T` is bounded and gives the canonical solutions, testing `∂̄(T k_w) = conj(g') k_w` against `χ/k_w`, with `χ` a radial bump on `D(w, αρ(w))`, gives `|g'(w)|ρ(w) ≤ C‖T‖`; so `g` is a polynomial, hence a symbol. That needs M3, and the present hypothesis is the one of the paper. No change requested.

## Minors: M3

**7. `theorem2`.**
- *Constant 2: correct.* With `ψ = 2φ`, `∂∂̄ψ = ¼Δ(2φ) = ½Δφ`, so the toolkit bound `∫|f|²e^{-ψ}/∂∂̄ψ` is `2∫|f|²e^{-2φ}/Δφ`. For `φ = |z|²`, `f = 1`: `Δφ = 4`, and the solution of minimal norm is `z̄` (orthogonal to the entire functions). Its norm squared is `∫|z|²e^{-2|z|²} = π/4`, and `∫e^{-2|z|²}/4 = π/8`. The quotient is exactly 2, so 1 is false and 2 is sharp for the standard Laplacian.
- *NOTEBOOK wording.* The paper never fixes the normalization of `Δ`. Write "false if `Δ` is the standard Laplacian `∂²/∂x²+∂²/∂y²`"; with `Δ = ∂∂̄` the constant 1 is true. Only `≲` is used later.
- *Deviation.* The paper asserts a solution for every `f ∈ L²_loc(Ω)`, also when the right side is `∞`; the Lean statement assumes it finite. Nothing later uses the infinite case. Fix: add to the docstring "The paper also asserts the existence of a solution when the integral is infinite; this is not used and not stated here."
- *Proof.* The public `exists_isWeakDbarSol_of_forall_setLIntegral_le` needs `K > 0` and cannot be used where `Δφ = 0`. Its private core `exists_solution_of_norm_le` (`AnalysisToolkit/Dbar/Duality.lean`) needs only continuity of `a`, `b`. Fix, add to the note: "copy the private lemma `exists_solution_of_norm_le` with its helpers `mulTest`, `mulDbarTest`; use `a = e^{ψ/2}`, `b = √Λ e^{ψ/2}`, and `F = f/b` where `b ≠ 0`, `F = 0` elsewhere. Then `bF = f` a.e. because `f = 0` a.e. on `{Λ = 0}`, and the solution is `a u`."

**8. `exists_polynomial_of_bounded`.**
- *Proof.* The Mathlib lemma found by the suggested search, `Differentiable.exists_eq_polynomial_eval_of_isBigO_pow`, takes a natural exponent, so it gives degree `≤ ⌈γ⌉`, not `≤ γ`. Fix, add: "first get a polynomial from `Differentiable.exists_eq_polynomial_eval_of_isBigO_pow` with `⌈γ⌉₊`; then `Polynomial.isEquivalent_cobounded_leading_monomial` and `|P'(z)| ≤ C|z|^γ` give `deg P' ≤ γ`." The second step was checked in Lean. Applying the first step to `g` itself, `|g(z)| = O(|z|^{γ+1})`, avoids an antiderivative. (Cauchy's estimates for the coefficients also work directly.)
- *Hypothesis.* `hγ : 0 ≤ γ` is not necessary: `ρ` is 1-Lipschitz for every `μ`, so `hρ` forces `γ ≥ -1` (checked in Lean), and for `-1 ≤ γ < 0` `g` is constant. The natural proof uses `hγ`, so keeping it is harmless.

**9. `le_setLIntegral_hankel_kernel`, blueprint.** The Cauchy and subharmonicity step is `AnalysisToolkit.ofReal_norm_deriv_sq_le_setLIntegral_ball` applied to `g - g(w)`, `R = αρ(w)`; name it. Delete "State α₀ ≤ 1/4 in a private lemma": the statement holds for every `α ≤ α₀`, so M4 takes `α = min α₀ (1/4)` (and a private lemma would not be visible in M4).

## Minors: M4

**10. `exists_isMulOperator`: `hB0 : 0 ≤ B` is redundant.** It is `(norm_nonneg _).trans (hB 0)` (checked in Lean). Fix: delete it.

**11. Hypotheses stronger than needed (optional).** `completeSpace_fockSpace`, `isHankelValue_iff`, `isCompactOperator_of_bounded_support`, `isCompactOperator_of_tendsto_zero` use `hφ` only through `hφ.continuous` (local boundedness of `K(z,z)` follows from `IsBergmanKernel.continuous`). They could take `(hφ : Continuous φ)`. Uniformity of the interface is a fair reason to keep them.

## Points checked and found correct
- **`fockSpace`, `IsHankelValue`, `IsHankelOperator`.** `u = ḡf - h` with `u, h ∈ L²` forces `ḡf ∈ L²`, so `IsHankelOperator` contains the assumption `ḡk_λ ∈ L²` of the paper, and Theorem 3 needs only `g` entire. Agreement on the `k_λ` is agreement on their span, and `IsHankelOperator.isHankelValue` extends it to every `f` with `ḡf ∈ L²`, which covers any dense set `A` of the paper. "For all `K`" is harmless: under `IsDoublingWeight` the kernel exists and is unique.
- **`bergmanMetric`.** The set is nonempty (normalized `(ζ-z)K(ζ,z)`, whose norm is not 0 by `eLpNorm_testSolution`) and bounded above (`norm_deriv_le_of_eq_zero`), so the `sSup` is not a junk value; `K(z,z) > 0`.
- **`lemma4`.** `2-δ` is false. For `dμ = |z|^a dm` one has `ρ(z) ≃ |z|^{-a/2}` for `|z| ≥ 1`, and by radial symmetry `d(0,R) ≃ R^{1+a/2}`, while `ρ(0)` is a constant. For `a ≥ 2` the exponent is `≥ 2 > 2-δ` for every `δ ∈ (0,1)`. Numerically (`a = 2, 4, 6`) the slopes of `log d(0,R)` are 2.00, 3.00, 4.00. The version with `1/δ` is `lemma2_6_far`, which depends only on `propext`, `Classical.choice`, `Quot.sound`.
- **Uniformity.** The constants of `lemma1`–`lemma6`, `norm_deriv_le_of_eq_zero`, `bergmanMetric_comparable`, (6), `le_setLIntegral_hankel_kernel` and `theorem3_norm` depend only on `Cd` (and `r`, `ε`, `k`, `α`), quantified in the right order. Those of `massRadius_growth` depend on `μ`, as they must.
- **Degenerate cases.** `z = ζ` (`lemma4`, `lemma5` with `0^0 = 1`, `lemma6` gives (3)); constant `g` (`T = 0`, both sides of Theorems 3 and 4 true); `γ = 0` (degree ≤ 1, attained by `φ = |z|²`, `g = z`); the quotients `0/0 = 0` and `a/0 = ∞` of `theorem2` in `[0,∞]`; in (7) `S = ∅`, `ε = ∞` and `R < 0`.
- **Written proofs.** (5), `isHankelOperator_iff_isCanonicalSolution`, (6) with its factor `e^{4A}`, Theorem 3, (7) and Theorem 4 are complete. The inclusion `D(w, αρ(w)) ⊂ {|z| ≥ R}` for `|w| ≥ 2R + ρ(0)` is right.
- **Theorem 1 and Proposition 1** are not restated: `WeightedFock.theorem1_1_phiDist` is Theorem 1, and `WeightedFock.proposition2_9` with `IsRegularization` contains all of Proposition 1, both with constants depending only on `Cd`.
- **Library names.** All those cited in M1–M4 exist, and those opened have the hypotheses needed, apart from findings 3, 4, 7, 8.
- **Interfaces.** The uses in M7 and M8 of `IsMulOperator`, `le_setLIntegral_hankel_kernel`, `norm_hankel_apply_le`, `isHankelOperator_id_iff` and `lemma5` agree with the signatures here (statements and notes read only).

## NOTEBOOK candidates, checked against the PDF
1. Lemma 4: exponent `2-δ` false, `1/δ` correct (p. 355). Confirmed.
2. Theorem 2: constant (p. 356). Confirmed, with the wording of finding 7.
3. Remark after Theorem 3 (p. 357): "degree smaller than the order of decay of ρ" is false (`φ = |z|²`, `g = z`: order 0, degree 1); it should be `deg g ≤ γ + 1`. "ρ has to be bounded" fails for constant `g`. Confirmed.
4. Proof of Theorem 4 (p. 357): `sup ρ < ∞` fails for constant `g`. Confirmed.
5. New, misprints: in (6) the factor `e^{-2φ}` is missing in the middle integral (p. 356); in the last display of the proof of Theorem 3 the left side should be `|g'(λ)ρ(λ)|²` (p. 357), and `‖H k_λ‖ < M` gives `M²`, not `M`, in the display before it (p. 356); the first display of the proof of Theorem 4 needs `≲`, not `≤` (p. 357); `λ ∈ 𝔻` should be `λ ∈ ℂ` (p. 356).
