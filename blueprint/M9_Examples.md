# M9. φ = |z|^m
`MMO.example_rpow`: ρ(z) ≃ (1+|z|)^{1-m/2}. (⇒) S^p implies bounded, so |g'|ρ ≤ B and g is a polynomial (`exists_polynomial_of_bounded` with (2) or directly). For g of degree d ≥ 1, |g'(z)| ≃ |z|^{d-1} at infinity, and by Theorem 5 ∫(1+|z|)^{(d-1)p+(1-m/2)(p-2)}dm < ∞,
that is (d-1)p+(1-m/2)(p-2) < -2, which is dp < m(p-2)/2. For d = 0 the inequality holds because m > 0, p > 2. (⇐) the same computation. Mathlib: `integrable_one_add_norm`, `integrable_rpow_neg_one_add_norm`-type lemmas; for divergence compare with polar coordinates or with annuli.
Lemmas. `Polynomial.isEquivalent_cobounded_leading_monomial` for P' with `Polynomial.natDegree_derivative`: c|z|^{d-1} ≤ |P'(z)| ≤ C|z|^{d-1} for |z| > R ≥ 1. There |z| ≤ 1+|z| ≤ 2|z|, so the integrand is comparable to |z|^s, s = (d-1)p+(1-m/2)(p-2), and
`TauCeti.integrableOn_norm_rpow_compl_closedBall_iff` (`IntegrableOn ‖x‖^s (closedBall 0 R)ᶜ ↔ s < -finrank`) gives both directions; on `closedBall 0 R` the integrand is bounded. Treat d = 0 first (g' = 0; d - 1 is a real exponent).

## Implementation notes
* `memSchatten_hankel_rpow_iff` is proved.
* (⇒) takes the polynomial from `IsHankelOperator.exists_polynomial` (M3), so neither `massRadius_growth` nor `exists_polynomial_of_bounded` is
  needed (SIMPLIFICATION). Then both directions are one equivalence for a polynomial symbol, `lintegral_polynomial_lt_top_iff`.
* The bounds `c|z|^{d-1} ≤ |P'(z)| ≤ C|z|^{d-1}` are `exists_norm_eval_bounds`; comparison of `(1+|z|)^t` with `|z|^t`, for `t` of either sign, is
  `MMO.ExMeasure.rpow_comparable`; together they give the two-sided bound of the integrand (`exists_norm_eval_rpow_mul_rpow_bounds`), and
  `integrable_iff_of_rpow_bounds` concludes with `TauCeti.integrableOn_norm_rpow_compl_closedBall_iff`.
