# Referee report rv3: M7, M8, M9 and the list of main statements

Read: the printed paper (inequality (8), Theorem 5, Section 4, introduction) and the arXiv source, `Defs`, all statements of
`FockHankel/*.lean`, `blueprint/M1…M9`, `comparator/config.json`. Lean was run only on private files in `scratch/` (ignored by git).

## Verdicts

| Part | Statements | Written proof |
|---|---|---|
| M7 `SchattenHankel` | correct and faithful; one superfluous hypothesis (3) | correct after (2) |
| M8 `CanonicalOperator` | correct and faithful | right idea, but the citations for `lintegral_kernel_rpow_le` do not close: (1) |
| M9 `Examples` | correct and faithful | correct, too short: (7) |
| `comparator/config.json` | every numbered statement of the paper is covered | – ; some unnumbered claims are missing: (8) |

No blocker. Two majors, (1) and (2); both concern only the text of the blueprint, no statement changes because of them.
(3), (4), (5) and (8) change or add statements, so decide on them before the freeze.

## What was checked in Lean

Compiled with `scripts/lbuild --file`, from the scaffold's own statements (so modulo their `sorry`):
* `lintegral_kernel_rpow_le`, complete, by the route of (1), from `lemma2`, `lemma2_7`, `massRadius_rpow_mul_exp_le`. Only `0 < q < 2` is used.
* `canonical_fockSpace_memSchatten_iff` from `theorem5` and `isHankelOperator_id_iff`.
* `theorem8`, both directions, from `theorem7`, `theorem1_2`, `lintegral_kernel_rpow_le`, by the route of (6). The unitary operator
  `TauCeti.weightL2Isometry` was replaced by a `sorry` with the same statement, because its module is not compiled in the store.
* "never in S^p" on `L²(e^{-2φ})` for all `0 < p ≤ 2`; uniqueness of `T` in `IsHankelOperator`; `T = 0` for constant symbols.
* the exponents: `(2-q)(p/q) = p-2` for conjugate `p, q`, and `(d-1)p + (1-m/2)(p-2) < -2 ↔ d < m(p-2)/(2p)` for `p > 2`.

Checked only on paper: the proofs of M7 and M9, and finding (3).

## Findings

**1. `lintegral_kernel_rpow_le`, blueprint M8 — major (proof text).**
Rows: `massRadius_rpow_mul_exp_le` turns `exp(-q d^ε)` into `exp(-(q/2) d^ε)`, and `q/2 < 1`. `FockHankel.lemma5` has coefficient 1 in the
exponent, so it does not apply. Columns: after replacing `ρ(z)^{-q}` by `ρ(ζ)^{-q}` the measure is still `dm(z)`, not `dσ(z)`; a second
exchange is needed and is not mentioned. Replace the far part by:
> Far part, for `s ∈ {2, 2-q}`: `∫ ρ(ζ)^{s-2} exp(-q d(z,ζ)^ε) dm(ζ) = ∫ ρ(ζ)^s exp(-q d^ε) dσ(ζ) ≤ C ρ(z)^s ∫ exp(-(q/2) d^ε) dσ(ζ) ≤ A ρ(z)^s`, by
> `massRadius_rpow_mul_exp_le` with `c = q` and exponent `s`, then `WeightedFock.lemma2_7` with `c = q/2`, `k = 0`, and `phiDist_comm`.
> Rows: `s = 2`, times `ρ(z)^{-q}`. Columns: `s = 2-q` with `z` and `ζ` exchanged; nothing else is needed.

Near part: say that `ζ = z` is a null set (no bound for `G` there); that `dist z ζ ≤ ρ(z)` is closed, so `lemma2` is used with `r = 2`, and
`|z-ζ| < 2ρ(z) ≤ 2cρ(ζ)`; and that the integral is `MMO.ExMeasure.lintegral_ball_zero_norm_rpow` with `γ = -q`, after a translation
(`lintegral_ball_inv_dist_le` is only `q = 1`).

**2. `lintegral_norm_normKernel_rpow_le`, blueprint M7 — major (proof text).**
"The index set is countable (F² is separable) or sum over finite sets": the second alternative is wrong. Here one needs `∫⁻ ∑' ≤ ∑' ∫⁻`, which
fails for uncountable index sets (`f_i = 1_{i}`, `i ∈ ℝ`) and does not follow from finite sums. Write instead:
> `lintegral_mono` (no measurability of `w ↦ ‖T (k w)‖` is needed), then `lintegral_tsum`, for which the index must be countable and each
> `|e_i(w)|²` measurable (entire representative). Countable: `fockMeasure φ` is s-finite, so `Lp.SecondCountableTopology` applies, `fockSpace φ` is
> separable, and `Orthonormal.countable_of_separableSpace` (Tau Ceti, `Analysis/InnerProductSpace/Orthonormal/Basic`).

In `memSchatten_mulOperator` the inequality needed is the opposite one, `∑' ∫⁻ ≤ ∫⁻ (bound)`, and there finite sets do suffice.

**3. `memSchatten_mulOperator` — minor (superfluous hypothesis, docstring).**
`hc : IsCompactOperator M` is not needed. For every Hilbert basis `(b_i)`, Jensen for the probability measure `|b_i|² dν` gives
`‖M b_i‖^p ≤ ∫ |m|^p |b_i|² dν`; for finite sets of indices `∑ |b_i(z)|² ≤ K(z,z) ≤ C e^{2φ(z)}/ρ(z)²`, so `∑ ‖M b_i‖^p ≤ C ∫ |m|^p ρ⁻² dm`, and
`memSchatten_iff_forall_hilbertBasis` gives `M ∈ S^p`. Fix: delete `hc` and use this proof (shorter than the Toeplitz argument). In that case
`inner_adjoint_comp_self_eq` is used by nothing: keep it only as the displayed formula of the paper. Docstring: it says "if `m` is bounded" and
"then `M* M ∈ S^{p/2}`", and neither is in the statement. Proposed: "if `∫ |m|^p ρ⁻² dm < ∞`, `p ≥ 2`, then `M f = m f` is in `S^p`."
For `∑ |b_i(z)|² ≤ K(z,z)` prefer Bessel with `kernelVec`/`inner_kernelVec`: `hasSum_kernel` is about `RKHS.kernel` on `weightedBergmanSpace`.

**4. Smaller hypotheses — minor.**
`lintegral_kernel_rpow_le`: `1 ≤ q` can be `0 < q` (checked in Lean). `tendsto_of_lintegral_lt_top`: `2 ≤ p` can be `0 < p`, because `lemma2` is
two-sided, so `ρ(z)^{p-2} ≤ C ρ(ζ)^{p-2}` for either sign of `p-2`.

**5. Never in `S^p` for `p ≤ 2` — minor.**
`theorem5_hilbertSchmidt` treats `0 < p ≤ 2`, but `canonical_fockSpace_not_hilbertSchmidt` and `theorem8_not_hilbertSchmidt` only `p = 2`. Proposed for both:
`{p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2)` and `¬ MemSchatten p T`. The proof is the same (checked in Lean). The converse of
`theorem5_hilbertSchmidt` (constant `g`: `T = 0`) is true and could be added; it shows that the statement is not vacuous.

**6. `theorem8` (⇐), blueprint M8 — minor (proof text).**
The step "ρ is bounded, so N is bounded" is correct (`cρ(z)^p ≤ ∫ρ^{p-2}`) but not needed: Theorem 7 gives a bounded `S`, `U⁻¹SU f` is a.e. equal to
`kernelOp φ Cφ f`, so this function is in `L²(ν)`, solves the equation by `theorem1_2`, and is itself the solution `v` that `theorem1_2` asks for.
Missing names: `isAdmissible_of_memLp`, `memLp_fockMeasure_iff`, `IsCanonicalSolution.congr_ae`, and for the unitary operator `TauCeti.weightL2Isometry`
(`TauCeti/MeasureTheory/Function/WeightL2Isometry.lean`, weight `e^{-2φ}`). That module is not compiled in the store: run
`scripts/build_tauceti_module TauCeti.MeasureTheory.Function.WeightL2Isometry` first. The lemmas `ae_volume_of_ae_fock` and
`memLp_coeFn_mul_exp` of `WeightedFock/Compactness.lean` are private.

**7. `memSchatten_hankel_rpow_iff`, blueprint M9 — minor (proof text).**
Name the lemmas. Growth: `Polynomial.isEquivalent_cobounded_leading_monomial` for `P'`, with `Polynomial.natDegree_derivative`, gives
`c|z|^{d-1} ≤ |P'(z)| ≤ C|z|^{d-1}` for `|z| > R`, `R ≥ 1`. There `|z| ≤ 1+|z| ≤ 2|z|`, so the integrand is comparable to `|z|^s`,
`s = (d-1)p+(1-m/2)(p-2)`. Both directions: `TauCeti.integrableOn_norm_rpow_compl_closedBall_iff` (`IntegrableOn ‖x‖^s (closedBall 0 R)ᶜ ↔ s < -finrank`),
which contains the logarithmic case; on `closedBall 0 R` the integrand is bounded. This replaces "`integrable_one_add_norm`, … or annuli".
For (⇒), `exists_polynomial_of_bounded` needs `c/|z|^γ ≤ ρ(z)`: take it from `massRadius_growth`. Treat `d = 0` first (`g' = 0`; `d - 1` is a real exponent).

**8. Claims of the paper that are not in `config.json` — minor.**
All numbered statements are there: Lemmas 1–6, (2), (3) (in `lemma6`), Proposition 1 (`proposition2_9`), Theorem 1 (`theorem1_1_phiDist`), Theorems 2–5,
Theorem 6 (`theorem1_2`), Theorems 7, 8, (5), (8), (9) = (1), and the compactness criterion of [18] (`theorem1_3`). Missing, unnumbered or partial:
* a. introduction, "or, equivalently, `∂̄Nf = f` and `Nf ⟂ F²_φ`": add `WeightedFock.isCanonicalSolution_iff` (proved already). It matters, since
  the statements use minimal norm and the paper's proofs use orthogonality.
* b. Section 3, "Span{k_λ} is dense in F²_φ": add `FockHankel.dense_span_kernelVec`.
* c. formula (4) for a single `f`: `isHankelOperator_id_iff` and `IsHankelOperator.isHankelValue` assume that the operator is bounded on `F²_φ`; the paper
  does not. Proposed: for `f ∈ fockSpace φ` with `z̄ f ∈ L²(ν)` and `u : Lp ℂ 2 (fockMeasure φ)`, `IsCanonicalSolution φ f u ↔ IsHankelValue φ (fun z ↦ z) f u`.
* d. introduction, "that is, `g` is a polynomial": it follows from `exists_polynomial_of_bounded`, `massRadius_growth` and `theorem3`, but is nowhere stated for
  the operator. Proposed: `IsHankelOperator φ g T → ∃ P : Polynomial ℂ, ∀ z, g z = P.eval z`.
* e. Section 3, "z̄f ∈ L² does not hold for all f ∈ F²_φ (see e.g. [13])": quoted, not used. True for every doubling weight: otherwise multiplication by
  `z` is bounded on `F²_φ` (closed graph), but `⟨z k_w, k_w⟩ = w`. Optional.

The claims quoted for `φ = |z|^m` are covered: `memSchatten_hankel_rpow_iff`, and `theorem8_not_hilbertSchmidt` with `isDoublingWeight_rpow`.

**9. Uniqueness of `T` — minor.**
Theorem 5 is printed for a given bounded `H_ḡ`; the Lean statement is `∃ T, … ∧ MemSchatten p T`. They agree because `T` is unique, but no lemma says so
for `IsHankelOperator` (for `N` it is `IsCanonicalSolution.ae_eq`). Add to M2, and mention in the docstrings of `theorem3`, `theorem4`, `theorem5`:
`theorem IsHankelOperator.unique (hφ) (hg) (hT : IsHankelOperator φ g T) (hT' : IsHankelOperator φ g T') : T = T'`. Proof, checked in Lean:
`ContinuousLinearMap.ext_on (dense_span_kernelVec hφ hK)` and `apply_normKernel` for both.

## Answers to the suspicious points

* *"N ∈ S^p"*: correct. `N` is bounded in the statement, unique, and the minimal-norm definition is equivalent to `⟂ F²_φ` (`isCanonicalSolution_iff`).
  The left side is not vacuous: the Bergman kernel exists (`existsUnique_isBergmanKernel`) and every `k_w` is an element of `F²_φ` (`kernelVec`).
  `theorem8_not_hilbertSchmidt` says nothing when `N` is unbounded, which is right.
* *Junk values*: none. `ρ > 0` for a doubling weight, so all bases of `rpow` are `≥ 0`, the denominators are positive, and `ofReal` is applied to nonnegative numbers.
* *(8)*: the constant is the one of (3), so it depends on neither `p` nor `T`. If the right side is `∞` it stays `∞` because `C > 0`. Jensen's inequality
  (`∑|⟨e_i,k_w⟩|² = 1`, `p/2 ≥ 1`) replaces the interpolation correctly and gives a better constant. At `p = 2` it is the paper's computation.
* *`lintegral_kernel_rpow_le`*: `p/q = p-1`, `(2-q)(p-1) = p-2`. `q < 2` is necessary (near part). The column estimate is true, see (1).
* *`theorem5_hilbertSchmidt`*: true for `0 < p ≤ 2`: `S^p ⊂ S²`, `∫|g'|² dm < ∞`, so `g' = 0`. The sub-mean value lemma is
  `AnalysisToolkit.ofReal_pi_mul_sq_mul_norm_rpow_le_setLIntegral_ball` (name it in M7, also for `tendsto_of_lintegral_lt_top`); end with `is_const_of_deriv_eq_zero`.
* *`memSchatten_hankel_rpow_iff`*: `deg g < m(p-2)/(2p)` is right. Degree 0 (and `g = 0`, `natDegree 0 = 0`) is always allowed since `m > 0`, `p > 2`.
  The bound is `< m/2`, so for `m ≤ 2` only constants remain. `ρ ≃ (1+|z|)^{1-m/2}` holds for all `m > 0` (`example_rpow`).
* *Library names*: the other names cited in M7–M9 exist with suitable hypotheses.

## NOTEBOOK candidates (checked in the PDF)

* p. 361, estimate of `∫|C(z,ζ)|^{p'} dm(z)`: the last display has `dm(z)/ρ²(ζ)`. Lemma 5 needs `dm(z)/ρ²(z)`; read `ρ²(z)` (true by the same Lemmas 3–4).
* p. 359–361: Lemma 5 is stated for `dμ` and used for `ρ⁻² dm`; the paper refers to Proposition 1. In Lean both are in `lemma5`.
* p. 358, proof of Theorem 5: "in order to show that `M_{b'ρ} ∈ S^p`" should be `M_{g'ρ}`.
* p. 358, "cannot be Hilbert–Schmidt for nonconstant symbols": the unstated step is that an entire function in `L²(dm)` is 0.
* p. 356, "For λ ∈ D" should be `λ ∈ ℂ`.
