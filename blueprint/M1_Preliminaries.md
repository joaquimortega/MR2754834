# M1. Preliminaries (Section 2)
Everything is uniform in the doubling constant `Cd`. First look in `MarcoMassanedaOrtega/{Doubling/*,Metric,Integrals}.lean`, `WeightedFock/{Metric,Integrability,Diagonal,MainEstimate,TestFunctions}.lean`.

**lemma1.** Iterated doubling: for discs that meet, r > r': μ(D)/μ(D') ≤ C (r/r')^s. Reverse doubling: μ(D)/μ(D') ≥ c (r/r')^t with t, c > 0, c ≤ 1 (D' ⊂ 3D). Take γ ≤ min(1/s, t).
Left: if the ratio q ≥ 1, q^γ ≤ max(q^{1/s},1) ≤ C (r/r'); if q < 1, q^γ ≤ 1 ≤ r/r'. Right: r/r' ≤ (q/c)^{1/t} ≤ (q/c)^{1/γ} because q/c ≥ 1 and 1/t ≤ 1/γ.

**lemma3.** Let τ = |z-ζ| ≥ ρ(z). ρ is 1-Lipschitz so ρ(ζ) ≤ ρ(z)+τ ≤ 2τ. Let B = D(ζ, 4τ) ⊇ D(z, ρ(z)). With `lemma1`-type bounds, c (τ/ρ(ζ))^t ≤ μ(B) ≤ C (τ/ρ(z))^s,
because μ(D(z,ρ(z))) = μ(D(ζ,ρ(ζ))) = 1. So ρ(z)/τ ≤ C (ρ(ζ)/τ)^{t/s} and ρ(z)/ρ(ζ) ≤ C (τ/ρ(ζ))^{1-t/s}; we may take 0 < t/s < 1 (enlarge s). δ = t/s.

**massRadius_growth (2).** Upper: if 0 ∉ D(z), `lemma3` with ζ = 0: ρ(z) ≤ C ρ(0)^δ |z|^{1-δ}. If 0 ∈ D(z), `lemma2` gives ρ(z) ≤ c ρ(0) ≤ c ρ(0) |z|^{1-δ} as |z| > 1. β = 1-δ.
Lower: R = |z| + 1 + ρ(0) + ρ(z) is ≤ C|z|. c (R/ρ(z))^t ≤ μ(D(z,R)) ≤ μ(D(0,2R)) ≤ C (R/ρ(0))^s; so ρ(z) ≥ c R^{1-s/t} ≥ c |z|^{-γ}, γ = max(s/t-1, 1). (MMO may contain it: Remark 1.)

**lemma2.** In `MarcoMassanedaOrtega/Doubling`. **lemma4.** `lemma2_6_near`, `lemma2_6_far`. The upper exponent `2-δ` of the paper (and of [mmoc]) is false; `1/δ` is right.
**lemma5.** `lemma2_7` with c = 1; for z = ζ, k = 0 note `0^0 = 1`.
**lemma6.** |K(z,ζ)| ≤ √K(z,z)√K(ζ,ζ) is Cauchy–Schwarz (`norm_sq_le`); the lower bound is `proposition2_11_lower` with `proposition2_10` (K(z,z) ≃ e^{2φ}/ρ²) and `lemma2`.

**norm_deriv_le_of_eq_zero** ([mmoc, Lemma 20] for p = 2). On D(z,ρ(z)) there is a holomorphic G with |φ - Re G| ≤ A(Cd) (local approximation of a weight, `IsSubharmonicWeight.exists_differentiableOn_re_approx`,
see how `WeightedFock/Diagonal.lean` or `MainEstimate.lean` do it). |f(ζ)| ≤ √K(ζ,ζ) ‖f‖ ≤ C e^{φ(ζ)}/ρ(ζ) ‖f‖. F = f e^{-G} has F(z) = 0 and F'(z) = f'(z) e^{-G(z)}; Cauchy's estimate on |ζ-z| = ρ(z)/2 gives
|f'(z)| e^{-φ(z)-A} ≤ (2/ρ(z)) max |f| e^{-φ+A} ≤ C ρ(z)⁻² ‖f‖.

**bergmanMetric_comparable.** Upper: the previous lemma and √K(z,z) ≥ c e^{φ}/ρ; the set in the `sSup` is bounded above. Lower: f(ζ) = C_z (ζ-z) K(ζ,z), normalized. By `eLpNorm_testSolution` (the function conj(ζ-z) k_z has the same modulus)
‖(ζ-z)K(·,z)‖ ≤ C ρ(z) √K(z,z), so C_z ≥ 1/(C ρ √K), f'(z) = C_z K(z,z), and f'(z)/√K(z,z) ≥ 1/(C ρ(z)). The norm of (ζ-z)K(·,z) is not 0.

## Pointers (referee 1; scratch proofs in `/data/lean/papers-lean/MR2754834/scratch/rv1/`, read only)
Numbering is shifted: `MMO.lemma2` is Lemma 3 of this paper. Write `MMO.` explicitly inside `namespace FockHankel`.
- `lemma1`: `MMO.lemma1` (it has r' ≤ r). `massRadius_growth`: `MMO.remark1_five`, with 1/‖z‖^γ = ‖z‖^(-γ). `lemma2`: `MMO.corollary3` with radius `max r 1`. `lemma3`: `MMO.lemma2`.
- `lemma4`: `lemma2_6_near Cd r`; `lemma2_6_far` has the strict inequality r ρ(z) < |z-ζ|, so apply it with r/2; take the maximum of the two constants.
- `lemma6`: `proposition2_10` at z and at ζ; `lemma2` is not needed.
- `norm_deriv_le_of_eq_zero`: use this proof instead of the one above: apply `WeightedFock.lemma2_8c Cd one_pos (r := 1/2)` to the entire function F = `dslope f z`, F(z) = f'(z). Where |ζ-z| ≥ ρ(z)/2, |F| ≤ 2|f|/ρ(z), so |f'(z)|²e^{-2φ(z)} ≤ (C/ρ²)(4/ρ²)‖f‖².
  (The first proof needs `MMO.lemma13_holomorphic Cd 1` for the approximation.)

## Implementation notes
All declarations of `Preliminaries.lean` are proved.
- `lemma1`, `massRadius_growth`, `lemma2`, `lemma3`, `lemma4`, `lemma5`: corollaries of `MMO.lemma1`, `MMO.remark1_five`, `MMO.corollary3`, `MMO.lemma2`, `lemma2_6_near`/`_far` (the latter with `r/2`), `lemma2_7`, as in "Pointers". The proofs written above are not repeated.
- NOTEBOOK (`lemma4`): the upper exponent `2-δ` of the paper is false; the correct one is `1/δ`.
- `lemma6`: the constant is `max (max D (D/c)) c⁻¹` (`D` from `proposition2_10`, `c` from `proposition2_11_lower`); `lemma2` is not used.
- SIMPLIFICATION (`norm_deriv_le_of_eq_zero`): `lemma2_8c` applied to `dslope f z`; no local approximation of the weight.
- SIMPLIFICATION (`bergmanMetric_comparable`, lower bound): for `f = (ζ-z) k_z / N`, `N = ‖(ζ-z) k_z‖`, one has `|f'(z)|/√K(z,z) = 1/N` exactly, so only the upper bound `N ≤ C ρ(z)` of `eLpNorm_testSolution` is needed.
- Quality pass: three private steps were split off: `sqrt_norm_self_comparable` (`K(z,z)^{1/2} ≃ e^{φ}/ρ`, used by `lemma6` and `bergmanMetric_comparable`), `setLIntegral_annulus_dslope_le` (the estimate of the difference quotient on the annulus) and `exists_le_norm_deriv_of_eq_zero` (the test function of the lower bound).
