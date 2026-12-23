# Blueprint: MR2754834

O. Constantin, J. Ortega-Cerdà, *Some spectral properties of the canonical solution operator to ∂̄ on weighted Fock spaces*, JMAA 377 (2011).
Source: `literature/2011JMAA.pdf` (authoritative) and `literature/arXiv-1007.1082v1.tex` (same mathematics, compared in full).
The statements are in the `.lean` files (`FockHankel/*.lean`); the documents `Mx_*.md` give the proofs as planned before the implementation, and their last section says where the Lean proof differs.

| Module | Lean file | Paper | Depends on |
|---|---|---|---|
| M1 | `Preliminaries.lean` | Section 2: Lemmas 1–6, (2), (3), Bergman metric | `WeightedFock`, `MarcoMassanedaOrtega` |
| M2 | `Hankel.lean` | Section 3 up to (5) | M1 |
| M3 | `Hormander.lean` (Theorem 2), `Boundedness.lean` | Theorems 2, 3, (6), Remark | M2 |
| M4 | `Compactness.lean` | Theorem 4, (7) | M3 |
| M5 | `Schatten.lean` | definition of S^p, Gohberg–Krein criterion | Tau Ceti `ApproximationNumber.*` only |
| M6 | `Russo.lean` | Theorem 7 | M5 |
| M7 | `SchattenHankel.lean` | (8), Theorem 5 | M4, M5 |
| M8 | `CanonicalOperator.lean` | Section 4, Theorem 8 | M6, M7 |
| M9 | `Examples.lean` | `φ = \|z\|^m` (introduction) | M8 |

Theorem 1 = `WeightedFock.theorem1_1_phiDist`, Proposition 1 = `WeightedFock.proposition2_9`, Theorem 6 = `WeightedFock.theorem1_2`, and the compactness
criterion of [jj] quoted in the introduction = `WeightedFock.theorem1_3` (vendored from MR2538941, proved there down to the axioms).
Definitions: `Defs.lean` (frozen). Nothing is assumed as a hypothesis: all quoted results are proved.

Parallel work: M1, M2, M5 are independent of each other in practice (M2 uses M1 only through its statements); M6 uses M5 through statements; and so on.
Notation in the documents: ρ = `massRadius μ`, d = `phiDist μ`, σ = `sigmaMeasure μ` = ρ⁻² dm, ν = `fockMeasure φ` = e^{-2φ}dm, D^r(z) = `rhoBall μ z r`.
