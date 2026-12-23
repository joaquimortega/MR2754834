# Referee report rv2: M5 (`Schatten.lean`) and M6 (`Russo.lean`)

## Verdicts

* **M5: accept after small changes.** All 12 statements are true and faithful to the paper. No blocker, one major finding (1).
* **M6: accept.** Both statements are true, and the new proof of Theorem 7 is correct with its constant. No blocker, no major finding.

How this was checked:

* By hand: every step, exponent and degenerate case (tables below).
* In Lean: I proved all the statements of both files in scratch files. Axioms are `propext, Classical.choice, Quot.sound` for the eight theorems (six of M5, two of M6) on which I ran
  `#print axioms`, and no scratch file contains `sorry`. A textual comparison with the frozen statements gives "same" for all, except `MemSchatten.of_norm_apply_le`,
  which I proved with the weaker hypothesis `0 < p` (finding 2). The versions with `omit` (finding 1) were compiled as well.
* The files are `scratch/s1.lean` (M5, about 320 lines), `scratch/s3.lean` (M6, about 480 lines) and `scratch/s4.lean` (`Schatten.lean` with the changes of
  findings 1 and 2, with `sorry`). They are in the worktree `rv2`; `scratch/` is gitignored, so they are **not committed**. They still have deprecation warnings.
* Numerically: see "Numerics".

## Findings

**1. MAJOR. `memSchatten_iff_tsum_lt_top`, `MemSchatten.isCompactOperator`, `MemSchatten.mono`, `MemSchatten.of_norm_apply_le`, `MemSchatten.comp_comp`: unused instance hypotheses.**
The `variable` block puts `[CompleteSpace _]` into every statement. With real proofs `linter.unusedSectionVars` fires on these five ("automatically included section
variable(s) unused in theorem"); with `sorry` it is silent, so the scaffold build does not show it. `GUIDE_impl.md` asks for silent linters, forbids suppressing them, and
freezes the statements: an implementer cannot satisfy all three. The fix has to be made before the freeze. Put before the docstrings:
```lean
omit [CompleteSpace E] [CompleteSpace F] in   -- memSchatten_iff_tsum_lt_top
omit [CompleteSpace E] in                     -- MemSchatten.isCompactOperator
omit [CompleteSpace E] [CompleteSpace F] in   -- MemSchatten.mono
omit [CompleteSpace E] in                     -- MemSchatten.of_norm_apply_le
omit [CompleteSpace E] [CompleteSpace F] [CompleteSpace G] [CompleteSpace H] in   -- MemSchatten.comp_comp
```
Checked: the file compiles with these lines, and with the proofs the warnings disappear. For `mono` the proof must not go through compactness (which needs `F` complete):
use `Summable.tendsto_atTop_zero`, so σ_n^p ≤ 1 eventually, so σ_n ≤ 1. None of the five is in the comparator challenge. The other modules have `variable` blocks too, and the
same test is worth making there.

**2. minor. `MemSchatten.of_norm_apply_le`: `2 ≤ p` is not needed.** It holds for all `0 < p`. Fix: replace `(hp : 2 ≤ p)` by `(hp : 0 < p)`, and in the docstring "`S ∈ S^p`, `p ≥ 2`" by
"`S ∈ S^p`, `p > 0`". Blueprint: "‖T x‖ ≤ C.toNNReal ‖S x‖ (`Real.le_coe_toNNReal`), so σ_n(T) ≤ C.toNNReal σ_n(S) by `singularValue_le_mul_of_forall_norm_apply_le`; compare the series." No case
distinction on the sign of C. (If the route of the paper through the criterion is preferred, leave `2 ≤ p`; the statement is true as it is.)

**3. minor. `ofReal_norm_apply_rpow_le`, blueprint: the inequality needs a precise reference.** The sum is infinite, the weights have Σw_i ≤ 1 and not = 1, and p/2 = 1 is allowed. So
`rpow_arith_mean_le_arith_mean_rpow` (finite, Σw = 1) and Hölder with `HolderConjugate` (p/2 > 1) do not apply directly. Replacement text: "For a finite set t,
`ENNReal.inner_le_weight_mul_Lp_of_nonneg t (hp : 1 ≤ p/2)` gives Σ_t w_i s_i² ≤ (Σ_t w_i)^{1-2/p}(Σ_t w_i s_i^p)^{2/p} ≤ (Σ_i w_i s_i^p)^{2/p}, with Σw_i = ‖x‖² ≤ 1 by `HilbertBasis.tsum_eNorm_inner_sq`; take the
supremum over t (`tsum_eq_iSup_sum`) and raise to p/2. The identity ‖T x‖² = Σw_i s_i² is `HilbertBasis.hasSum_inner_mul_inner x (T*T x)`."

**4. minor. `memSchatten_adjoint_comp_self_iff`, `exists_isSingularBasis`, blueprint: "T*T compact ⇒ T compact" has no library name.** I found no lemma for it.
`TauCeti/Analysis/Normed/Operator/Compact/HilbertAdjoint.lean` (`IsCompactOperator.adjoint`) has no `.olean` in the package store that I use, so by `GUIDE_impl.md` it cannot be imported.
The step can be avoided. Replacement text: "Private lemma: if T*T is compact, then T has a singular basis. `ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector` for the symmetric compact operator T*T gives a
Hilbert basis indexed by a subset of E (so `Type u`) with T*T b_i = ν_i b_i; put s_i = ‖T b_i‖, then ν_i = ⟨b_i, T*T b_i⟩ = s_i². `exists_isSingularBasis` follows because T*T is compact if T is (`IsCompactOperator.clm_comp`).
For `memSchatten_adjoint_comp_self_iff`, each side implies that T*T is compact; take this basis, which is singular for T with s and for T*T with s², and use `tsum_singularValue_rpow_eq` twice." The present proof of
`exists_isSingularBasis` (Schmidt series and extension of the orthonormal family) is also correct, but longer.

**5. minor. `tsum_singularValue_rpow_eq`, blueprint: the case distinction is not needed, and two facts should be said.**
`HilbertBasis.singularValue_eq_decreasingRearrangement` needs only that the images are pairwise orthogonal, not compactness. Replacement text: "s_i = ‖T b_i‖, and the T b_i are pairwise orthogonal. For t > 0,
#{n : σ_n > t} = #{i : s_i > t} in [0,∞]: `setOf_lt_decreasingRearrangement` if the right side is finite; if it is infinite, `lt_decreasingRearrangement_iff` gives σ_n > t for all n. Then `lintegral_rpow_eq_lintegral_meas_lt_mul`
for `Measure.count` on ℕ and on ι with the σ-algebra ⊤, and `lintegral_count`." Neither lemma assumes σ-finiteness, so ι may be uncountable.

**6. minor. `memSchatten_iff_forall_hilbertBasis`, blueprint: a shorter route for the compactness step.** The written argument is correct. It is shorter with `isCompactOperator_iff_tendsto_singularValue`:
if T is not compact there is ε > 0 with σ_n(T) > ε for all n, and `singularValue_le_nnnorm_comp_orthogonal` gives, for every finite-dimensional V, a unit x ⟂ V with ‖T x‖ ≥ ε. For the extension:
`Orthonormal.exists_hilbertBasis_extension` takes a *set*, so pass to the range of (x_n) (`Orthonormal.toSubtypeRange`) and pull the summable family back along the injection n ↦ x_n.

**7. minor. `exists_memSchatten_of_mixedNormPow`: the docstring claims more than the statement.** X and Y are fixed before `∃ C`, so formally C may depend on the types, while the docstring says "depends only on `p`". The
position of `∃ C` before μ, ν, G is right. Best fix, checked in Lean for jointly measurable G (the reduction of the general case is step 0 below): drop `∃ C : ℝ≥0, ∀` and state the bound with
```lean
ENNReal.ofReal (max 1 (2 ^ p * p / (p - 2))) * (mixedNormPow μ ν p q G + mixedNormPow ν μ p q fun y x ↦ conj (G x y))
```
(at p = 2 the quotient is 0 in Lean, and the constant is 1). Minimal fix: in the docstring write "the constant does not depend on the measures nor on the kernel". `theorem7` does not use the difference.

**8. minor. M6 blueprint, step 1: `integralOperatorLp` takes an operator-valued kernel** `K : α → β → F →L[𝕜] G` and row and column bounds in `ℝ≥0`. Add: "apply it to K x y = `ContinuousLinearMap.mul ℂ ℂ (G₁ x y)`,
‖K x y‖ₑ = ‖G₁ x y‖ₑ, with A = B = `t.toNNReal`; norm bound `norm_integralOperatorLp_le_max`, integrability `ae_integrable_apply_of_memLp`." It is visible with the present imports of `Russo.lean`. For the other part `integralOperatorL2` takes a class in
`Lp ℂ 2 (μ.prod ν)`: go from the class to G₂ with `MemLp.coeFn_toLp` and `Measure.ae_ae_of_ae_prod`; integrability is `ae_integrable_kernel_mul`.

**9. minor. M6 blueprint, step 1: avoid the division by a(x).** Write: "for (x,y) ∈ E_t, a(x)|G₁| ≤ t|G|^q (true also if G = 0 or a(x) = 0), so a(x)∫|G₁(x,y)|dν(y) ≤ t a(x); cancel if 0 < a(x) < ∞." If a(x) = 0 then G(x,·) = 0
a.e.; if a(x) = ∞ the row of E_t is empty, because t|G|^{q-1} < ∞ (not only null). The same for b. This holds for *every* x and y once G is jointly measurable.

**10. minor. M6 blueprint, step 2: h(t) < ∞ has a one-line proof.** On {t|G|^{q-1} < a(x)}: t^{p-2}|G|² ≤ a(x)^{p-2}|G|^q, because (q-1)(p-2)+q = 2. Integrating, and the same with b, h(t) ≤ t^{2-p}(A+B) < ∞ for every t > 0. The written argument
(monotone majorant with a finite weighted integral) is correct but needs more work in Lean.

**11. minor. M6 blueprint, "Measurability": the columns are missing.** "for a.e. x, only a null set of y" serves a, A and the operator; b and B need also "for a.e. y, only a null set of x"
(`Measure.ae_ae_of_ae_prod` after `Measure.measurePreserving_swap.quasiMeasurePreserving.ae`). Both mixed norms are then unchanged. Add also that (t,x,y) ↦ 1_{t|G|^{q-1}<a(x)}|G|² is jointly measurable, for Tonelli in t.

**12. minor. M6 blueprint, steps 4 and 5: names.** Step 4 is `ContinuousLinearMap.singularValue_add_le T₂ T₁ n` (σ_n(T₂+T₁) ≤ σ_n(T₂) + ‖T₁‖), not the index version. Step 5: apply `lintegral_rpow_eq_lintegral_meas_lt_mul` on (ℕ, count) to σ_n/2 instead of σ_n; this
gives the factor 2^p without the substitution s = 2t.

**13. minor. Deprecated names.** `AEStronglyMeasurable.enorm`, cited in M6, is deprecated (2026-11-06) in favour of `AEStronglyMeasurable.eNorm`; also `Measurable.enorm`, `enorm_ne_top`, `ENNReal.tsum_comm`, `ENNReal.tsum_le_tsum`, `ENNReal.tsum_eq_iSup_sum`,
`ENNReal.sum_le_tsum` (now `Measurable.eNorm`, `eNorm_ne_top`, `tsum_comm`, `tsum_le_tsum`, `tsum_eq_iSup_sum`, `sum_le_tsum`). Implementers need silent linters.

**14. minor. `MemSchatten` (`Defs.lean`), docstring: add "for `p > 0`".** For p = 0 no operator is in the class (0^0 = 1, the series is Σ1), and for p < 0 only finite-rank operators are (Lean's 0^p = 0). All the theorems assume `0 < p` or `2 ≤ p`, so nothing is wrong. Write
"For `p > 0`, by `memSchatten_iff_eigenvalues`, …". `FockHankelChallenge.lean` repeats this docstring and must be regenerated.

**15. minor. Overlap with Tau Ceti.** `TauCeti.OperatorIdealFamily.schatten 𝕜 p hp` (`Analysis/OperatorIdeal/Family/Schatten.lean`) is the same class for p ≥ 1: `mem_finiteSubmodule_schatten_iff` characterizes membership by `Summable fun n ↦ T.singularValue n ^ p`, and
`finiteSubmodule_schatten_le_of_le` is `mono`. It does not replace `MemSchatten`, because `memSchatten_adjoint_comp_self_iff` and `theorem5_hilbertSchmidt` are stated for all p > 0, so exponents below 1 occur. Mention it in the module docstring. I found no
Gohberg–Krein criterion and no Russo theorem there.

## Faithfulness

* **`MemSchatten`.** `ContinuousLinearMap.singularValue T : ℕ → ℝ≥0` is σ_n(T) = inf{‖T-R‖ : rank R ≤ n}, indexed from 0 (σ_0 = ‖T‖). In finite dimension it is the list of singular values followed by zeros, so for p > 0 every operator is in S^p, as it should be. In a
  non-separable space Σσ_n^p < ∞ forces σ_n → 0, hence T compact, and only countably many eigenvalues of T*T are nonzero. `memSchatten_iff_eigenvalues` is therefore the definition at the end of Section 2: T*T b = s²b with s ≥ 0 is equivalent
  to (T*T)^{1/2}b = s b; the zero eigenvalues, possibly uncountably many, contribute 0 because p > 0; the sum does not depend on the basis (`tsum_singularValue_rpow_eq`). In (⇐) the compactness is redundant; keep it, it is the text of the paper.
* **`memSchatten_iff_forall_hilbertBasis`.** The paper assumes separable spaces; here this is not needed. Index types in `Type u` (the universe of E) are enough: both bases built in (⇐) are indexed by subsets of E, and (⇒) holds for every index type
  (`tsum_norm_apply_rpow_le`). p = 2 is included and correct. In finite dimension both sides are true.
* **`mixedNormPow`.** `mixedNormPow μ ν p q G` is the p-th power of the norm of L^p(L^q) of the paper (inner variable y, exponent q; outer exponent p/q). The second use, `mixedNormPow ν μ p q (fun y x ↦ conj (G x y))`, is ∫(∫|G(x,y)|^q dμ(x))^{p/q}dν(y), the norm of G*. For
  ν = μ it is, up to names of bound variables, the hypothesis `h₂` of `theorem7`.
* **`theorem7`.** It agrees with the PDF and says more (absolute convergence for a.e. x, boundedness). The deviation: the paper takes any measure space, the Lean statement a σ-finite one. The library lemma `hilbertSchmidtEnergy_integralOperatorL2` needs σ-finiteness, and
  the hypotheses give it on the essential part of the kernel, since {a > 0} and {b > 0} are σ-finite. The docstring says it. Acceptable.
* I have no new NOTEBOOK candidate in this part: the definition, the criterion and Theorem 7 are correct in the paper.

## The proof of Theorem 7, step by step

Here g = |G|, q = p', p/q = p-1, (p-1)(q-1) = 1, (q-1)(p-2) = 2-q.

| Step | Check |
|---|---|
| 0. Representative | G = G' a.e. for μ⊗ν changes neither mixed norm, nor the integrals for a.e. x (finding 11). |
| a, b finite a.e. | A = ∫a^{p-1} < ∞ and p-1 > 0. Correct. |
| 1. Schur | Row and column integrals of \|G₁\| are ≤ t, so ‖T₁‖ ≤ t^{1/2}t^{1/2} = t. Cases a = 0, a = ∞, G = 0: finding 9. Correct. |
| 2. Hilbert–Schmidt part | The complement of E_t is the union of the two sets, so h(t) is at most the sum of the two integrals. t-integral: p-3 > -1, ∫_0^{a/g^{q-1}} t^{p-3}dt = (a/g^{q-1})^{p-2}/(p-2). Exponent of g: 2-(2-q) = q. Then ∬a^{p-2}g^q = ∫a^{p-2}·a = A, also where a = 0 (p > 2). If G = 0 the integrand is 0 (0·∞ = 0 in ℝ≥0∞). a = ∞ is a null set of μ⊗ν. Correct. |
| t → 0, t → ∞ | h(t) ≤ t^{2-p}(A+B): it may blow up at 0, where t^{p-3}h(t) is still integrable by step 2; at ∞ it tends to 0. No problem. |
| 3. Existence, independence of t | T = T₁ + T₂ at t = 1. For every t both integrals converge absolutely for a.e. x, so T₁^t f + T₂^t f = ∫G(·,y)f(y)dν(y) a.e. = T f. Correct. |
| 4. Counting | σ_n(T) ≤ t + σ_n(T₂^t); Chebyshev for the counting measure; Σσ_n(T₂^t)² = ‖G₂‖₂² ≤ h(t). Correct. |
| 5. Layer cake | s = 2t gives 2^p p∫t^{p-1}#{σ_n > 2t}dt ≤ 2^p p∫t^{p-3}h(t)dt ≤ (2^p p/(p-2))(A+B). Correct. |
| p = 2 | q = 2 and p/q = 1, so Σσ_n² = ‖G‖₂² = A = B, C = 1. Correct; the general constant tends to ∞ as p → 2⁺, so the separate case is necessary. |
| q → 1 (p → ∞) | For each finite p, q > 1, and this is used (0^{q-1} = 0). No uniformity is claimed: C grows like 2^p. |

## Numerics

300 kernels m×n (m, n ≤ 24) for each p ∈ {2.05, 2.5, 3, 4, 6, 12}: Gaussian, log-normal, sparse, constant and diagonal, with counting or very uneven weights μ, ν; 41 heights t from e^{-6} to e^{6} for each one.

| Quantity | Largest value | Bound of the proof |
|---|---|---|
| Σσ_n^p/(A+B) | 0.5000 for every p (value of the diagonal kernels, where A = B = Σσ_n^p) | C = 170, 28, 24, 32, 96, 4915 |
| norm, row and column integrals of G₁, divided by t | 1.0000 | 1 |
| t²#{σ_n > 2t}/h(t), with h(t) = ‖G₂‖₂² | 0.25 | 1 |
| relative error in ∫t^{p-3}(two integrals of step 2)dt = (A+B)/(p-2), by the closed form | 1e-14 | 0 |

The constant is far from sharp, which does not matter here.

## Hypotheses

Apart from findings 1 and 2, nothing is unused and nothing is missing. All the library declarations named in the two blueprint documents exist with the hypotheses needed, and are visible with the imports of the two files.
For M7: `completeSpace_fockSpace` is a theorem, not an instance, so `haveI := completeSpace_fockSpace hφ` is needed before the lemmas of M5 with E = `fockSpace φ` that keep `[CompleteSpace E]`.
