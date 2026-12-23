# M4. Theorem 4
**exists_isMulOperator**: |m f| ≤ B|f|. **isCompactOperator_of_bounded_support** (truncation, as in the paper): let ‖f_n‖ ≤ 1 with entire representatives. |f_n(z)| ≤ √K(z,z) is locally bounded, so by Montel (`TauCeti.montel`) a subsequence converges uniformly on compact sets;
‖M f_j - M f_k‖² ≤ B² sup_{|z|<R}|f_j-f_k|² ν(D(0,R)) → 0, so M f_{n_k} is Cauchy. (With the Cauchy criterion Fatou's lemma of the paper is not needed.) Shorter alternative, for the notebook only: M is Hilbert–Schmidt.
**isCompactOperator_of_tendsto_zero**: ‖M - M^R‖ ≤ sup_{|z|≥R}|m| → 0, and compact operators are closed; m is bounded.
**exists_setLIntegral_compl_ball_le (7)**: a finite δ-net f_1,…,f_N of S; for each f_j the tail tends to 0; ‖f‖_{L²(tail)} ≤ δ + ‖f_j‖_{L²(tail)}.
**theorem4.** (⇐) m = g'ρ is continuous and tends to 0, so bounded; T exists (Theorem 3). ‖T f‖ ≤ C‖M f‖ with M compact ⇒ T compact (T f_n is Cauchy if M f_n is).
(⇒) {T k_w} is the image of a bounded set under a compact operator: totally bounded. Given ε take R from (7). ρ(w) ≤ ρ(0)+|w| and α ≤ 1/4 give D(w,αρ(w)) ⊂ {|z| ≥ R} if |w| ≥ 2R+ρ(0). Then `le_setLIntegral_hankel_kernel` with α = min α₀ (1/4) and (5) give c(|g'(w)|ρ(w))² ≤ ε.
(The paper uses B = sup ρ < ∞, which fails for constant g; not needed. NOTEBOOK.)
