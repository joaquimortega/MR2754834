# Quality pass (Tau Ceti filters)

Final pass (23 December 2026) on the finished formalization (tag `proved`), with the guide `GUIDE_quality.md`: four agents on disjoint groups of modules, and a last pass over the whole project. The copied libraries `WeightedFock/` and `MarcoMassanedaOrtega/` were not part of it (they had their own).

Mechanical checks on the final tree:

* No `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `nolint` or `maxHeartbeats` in `FockHankel/`.
* The 41 theorems of `comparator/challenge.json` depend only on `propext`, `Classical.choice` and `Quot.sound`.
* The library builds without warnings with the Mathlib standard linter set.
* `#lint in FockHankel` (14 linters): 0 errors in 190 declarations, plus 107 automatically generated ones.
* No line is longer than 100 characters.
* `scripts/check_binders.py FockHankel`: 0 numerals or variables of doubtful type. In the statements of the comparator the only variable of type `ℕ` that Lean inferred is the index of the singular numbers.
* `scripts/check_statements.py scaffold-reviewed .`: no statement of the reviewed scaffold has changed; one name has: `exists_memSchatten_of_mixedNormPow` is now `exists_integralOperator_tsum_singularValue_rpow_le`.
* `lake comparator` accepts the 41 theorems (`comparator/last_run.log`).

What changed:

- **Q1, library duplicates.** Replaced by library lemmas: the multiplication operators on `L²`, the criterion of compactness by the image of the ball and the domination `‖Tx‖ ≤ C‖Sx‖`, the squared `L²` norm as an integral, the integral of `|z|^{-q}` over a disc (Tau Ceti),
  the self-adjointness of `T*T` (Mathlib), sums and multiples of weak solutions of `∂̄` and the continuity of the mass radius (AnalysisToolkit). `exact?` was tried on about 20 statements, mostly with only Mathlib imported; four attempts ended with a timeout, and the other helpers were
  compared by reading and searching only, so other duplicates cannot be excluded. `Hormander.lean` keeps a copy of private lemmas of the duality method of AnalysisToolkit, whose public theorem requires a positive weight. The sequential criterion of compactness could be shorter with
  `TauCeti.Topology.UniformSpace.Cauchy`, which is not compiled in the shared store: the short proof stays.
- **Q2, project duplicates.** One lemma each for: the tails of a convergent integral (`tendsto_setLIntegral_compl_ball`), the positivity of `K(w,w)` (`sqrt_norm_bergmanKernel_self_pos`), the singular basis of `T*T` (`IsSingularBasis.adjoint_comp_self`), the layer-cake formula
  (`tsum_ofReal_rpow_eq_lintegral_count`), orthogonality to all kernels (`eq_zero_of_forall_inner_kernelVec`), the boundedness of a continuous function that tends to `0` (`exists_norm_le_of_tendsto_zero`). Not merged: a few short identities for `|f|²e^{-2φ}`, private in two files, and
  short arguments that repeat private lemmas of the copied libraries, which are kept unchanged.
- **Q3, hypotheses and imports.** The private lemmas on singular numbers and integral operators are stated for `ℝ` and `ℂ`, and for s-finite measures where possible. Public statements that assume more than their proofs use, kept as reviewed: `theorem5` (true for `p = 2`),
  `memSchatten_mulOperator` (the compactness follows from the other hypotheses), and `completeSpace_fockSpace`, `isHankelValue_iff`, `isCanonicalSolution_iff_isHankelValue` (the continuity of `φ` is enough).
- **Q4, proofs.** Long proofs were split into lemmas that state a step of the blueprint. The longest declaration has about 80 lines.
- **Q5, names and docstrings.** Every public declaration has a docstring; the module docstrings say what is proved, how, and where it is in the paper.
- **Q6, blueprint.** Section "Implementation notes" in the documents, with the differences between the final proofs and the plan.
