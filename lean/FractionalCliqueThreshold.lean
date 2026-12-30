module

public import FractionalCliqueThreshold.FarkasDuality
public import FractionalCliqueThreshold.CorrectionAlgebra
public import FractionalCliqueThreshold.CertifiedWitnesses
public import FractionalCliqueThreshold.CertifiedWitnessesR4

/-!
# Root Library: Companion Lean 4.37.0 Formalization for Fractional Clique Decomposition Thresholds

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Imports the four zero-`sorry` Lean 4.37.0 modules formalizing:
1. `FractionalCliqueThreshold.FarkasDuality`: General hypergraph Farkas dual certificate theorem
   (`no_fractional_decomp_of_dual`, `no_fractional_decomp_of_int_dual`), exact Vandermonde
   8-class profile count identity (`profileCounts_sum_eq_choose3`), exact finite-`s` blow-up
   ordered target polynomial (`eightClass_ordered_total_eq`, `ordered_target_neg_for_all_s_ge_two`),
   and blow-up minimum codegree bound (`blowup_min_codegree`).
2. `FractionalCliqueThreshold.CorrectionAlgebra`: Exact reciprocal residual identity
   (`exact_reciprocal_residual`), exact nonnegative correction weight identity
   (`exact_correction_mass_identity`), `q`-subset resampling mass preservation
   (`q_subset_resampling_preserves_mass`), hypercontractivity fourth-moment step
   (`hypercontractivity_step`), exact Hölder $L^1$–$L^2$–$L^4$ interpolation (`holder_l1_l2_l4`),
   and degree-`r` sign-ball positive-part lower bound (`pos_part_mean_lower_bound`).
3. `FractionalCliqueThreshold.CertifiedWitnesses`: Kernel-verified (`decide`, zero `native_decide`)
   exact dual inequalities, slope/intercept identities, and all-`s ≥ 2` strict negativity for
   all nine explicit $r = 3$ lower-bound witnesses `q = 4..12` (`3/4, 6/7, 10/11, 12/13, 15/16,
   17/18, 19/20, 22/23, 24/25`) plus exact base-graph triple counts and pair codegrees for
   `PG(2,3)`, `AG(2,3)`, `STS(15)_a6`, and `STS(21)_a8`.
4. `FractionalCliqueThreshold.CertifiedWitnessesR4`: Kernel-verified (`decide` / `decide +kernel`,
   zero `native_decide`) 15-type Rule-B profile Vandermonde identity, exact ordered quartic
   polynomial identity, all-`s ≥ 3` strict negativity, exact rational densities, and base 4-graph
   exact triple codegree `D = 1` for all four base 4-graphs (`AG(3,2) = SQS(8)`, `MaxPack(12)`,
   `PSL(2,19) SQS(20)`, `AG(5,2) = SQS(32)`) and all five explicit $r = 4$ lower-bound witnesses
   `q = 5..9` (`9/10, 13/14, 23/24, 37/38, 45/46`).
-/
