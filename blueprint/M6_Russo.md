# M6. Theorem 7 (Russo)
The paper only quotes it. The proof below is direct and self-contained, and it is not the one of the cited paper; we did not check whether it is known (truncation at a height depending on the point; no interpolation). q = p', so p/q = p-1 and (p-1)(q-1) = 1.
Put a(x) = ∫|G(x,y)|^q dν(y), b(y) = ∫|G(x,y)|^q dμ(x), A = ∫a^{p-1}dμ, B = ∫b^{p-1}dν (`mixedNormPow`), both finite. a < ∞ μ-a.e., b < ∞ ν-a.e.

**p = 2.** ‖G‖_{L²(μ×ν)}² = A < ∞: the operator is Hilbert–Schmidt, Σσ_n² = ‖G‖₂² (`integralOperatorL2`, `hilbertSchmidtEnergy_integralOperatorL2`, `tsum_singularValue_sq_eq_hilbertSchmidtEnergy`).

**p > 2.** For t > 0 let E_t = {(x,y) : a(x) ≤ t|G|^{q-1} and b(y) ≤ t|G|^{q-1}}, G₁ = G·1_{E_t}, G₂ = G - G₁. All in ℝ≥0∞.
1. *Schur*: on E_t with G ≠ 0, |G| = |G|^q |G|^{1-q} ≤ t|G|^q/a(x). So ∫|G₁(x,y)|dν(y) ≤ t (if a(x) = 0 then G(x,·) = 0 a.e.; if a(x) = ∞ the row is excluded or null), and ∫|G₁|dμ(x) ≤ t for a.e. y. Schur's test (`TauCeti.MeasureTheory.Integral.SchurTest`,
   `integralOperatorLp`): an operator T₁ of norm ≤ t.
2. *Hilbert–Schmidt part*: h(t) = ‖G₂‖₂² ≤ ∬_{t|G|^{q-1} < a(x)}|G|² + ∬_{t|G|^{q-1} < b(y)}|G|². By Tonelli
   ∫_0^∞ t^{p-3} ∬_{t|G|^{q-1}<a(x)}|G|² dt = ∬|G|² (a(x)/|G|^{q-1})^{p-2}/(p-2) = (p-2)⁻¹∬ a(x)^{p-2}|G|^q = A/(p-2),
   because (q-1)(p-2) = 1-(q-1) = 2-q, so the exponent of |G| is 2-(2-q) = q. The same with b. Hence ∫_0^∞ t^{p-3}h(t)dt ≤ (A+B)/(p-2). The bound of h is nonincreasing in t, so h(t) < ∞ for every t > 0.
3. *Existence of T*: with t = 1, T = T₁ + T₂; the integrals ∫G(x,y)f(y)dν(y) converge absolutely for a.e. x since both parts do. T does not depend on t: for every t, T = T₁^t + T₂^t.
4. *Counting*: σ_n(T) ≤ ‖T₁^t‖ + σ_n(T₂^t) ≤ t + σ_n(T₂^t) (`singularValue_add_index_le` or Basic). So #{n : σ_n(T) > 2t} ≤ #{n : σ_n(T₂^t) > t} ≤ t⁻²Σσ_n(T₂^t)² = h(t)/t².
5. *Layer cake*: Σσ_n(T)^p = p∫_0^∞ s^{p-1}#{σ_n > s}ds = 2^p p∫_0^∞ t^{p-1}#{σ_n > 2t}dt ≤ 2^p p∫t^{p-3}h(t)dt ≤ (2^p p/(p-2))(A+B). C = 2^p p/(p-2) (C = 1 for p = 2).
Measurability: a, b by `AEStronglyMeasurable.enorm` and Tonelli; replace G first by a strongly measurable representative (this changes, for a.e. x, only a null set of y).
**theorem7** is the case ν = μ, with `memSchatten_iff_tsum_lt_top`; (fun y x ↦ conj (G x y)) is G*.
Work in pieces: (a) Schur part, (b) Tonelli computation, (c) counting, (d) assembly.

**Implementation.** Referee 2 proved everything in Lean before the implementation (files not kept in the repository), with remarks in `reviews/rv2_schatten.md` (findings 7–13). In step 1 avoid the division by a(x): a(x)|G₁| ≤ t|G|^q.
In step 2, h(t) ≤ t^{2-p}(A+B) gives the finiteness. Step 4 is `ContinuousLinearMap.singularValue_add_le`.

## Implementation notes
Both statements of `Russo.lean` are proved (port of referee 2's proofs). Where the proofs differ from the text above:
* The steps are proved for a jointly measurable kernel; the general case takes `hG.mk` (`mixedNormPow_congr_ae`, `IsIntegralOperator.congr_ae`).
* The private predicate `IsIntegralOperator` states "T is the integral operator with kernel G"; `lowSet` is E_t and `tailSq` is one of the two integrals that bound h(t).
* Step 1 does not divide by a(x): it shows a(x)|G₁| ≤ t|G|^q and treats a(x) = 0 and a(x) = ∞ separately.
* Step 2: finiteness of h(t) follows from t^{p-2} tail(t) ≤ A (resp. B) for each of the two tails (`tailSq_lt_top`), not from monotonicity.
* Step 5 applies the layer-cake formula to σ_n/2, so no substitution s = 2t is needed.
* The steps that do not involve `mixedNormPow` are stated over any `RCLike` field; Schur's part and the estimates of the tails need only s-finite measures.
* `exists_memSchatten_of_mixedNormPow` is now `exists_integralOperator_tsum_singularValue_rpow_le` (its conclusion is the bound on `∑ σ_n^p`); it carries the explicit constant `max 1 (2^p p/(p-2))`.
