# M9. φ = |z|^m
`MMO.example_rpow`: ρ(z) ≃ (1+|z|)^{1-m/2}. (⇒) S^p implies bounded, so |g'|ρ ≤ B and g is a polynomial (`exists_polynomial_of_bounded` with (2) or directly). For g of degree d ≥ 1, |g'(z)| ≃ |z|^{d-1} at infinity, and by Theorem 5 ∫(1+|z|)^{(d-1)p+(1-m/2)(p-2)}dm < ∞,
that is (d-1)p+(1-m/2)(p-2) < -2, which is dp < m(p-2)/2. For d = 0 the inequality holds because m > 0, p > 2. (⇐) the same computation. Mathlib: `integrable_one_add_norm`, `integrable_rpow_neg_one_add_norm`-type lemmas; for divergence compare with polar coordinates or with annuli.
