/-
# Summary: claim-by-claim verdicts

Each paper statement is listed with the Lean declaration that settles it. See `PROOF_CHECK.md`
at the repository root for the discussion.

| Paper                          | Verdict                                   | Lean                                        |
|--------------------------------|-------------------------------------------|---------------------------------------------|
| Lemma 1                        | correct (both directions)                 | `lemma1`, `lemma1_converse`, `lemma1_iff`   |
| Supp. Prop. 1                  | proof presupposes the answer              | `prop1_as_stated`, `prop1_repaired`         |
| Supp. Prop. 2                  | correct                                   | `prop2`, `prop2_idealized`                  |
| Lemma 2 = Supp. Cor. 1         | true but trivial (constant answer)        | `lemma2_as_stated`, `lemma2_repaired`       |
| Supp. Lemma 1 (A.3)            | "if" direction false                      | `suppLemma1_if_fails`                       |
| Theorem 1 (polytopes)          | vacuous: no optimal algorithm exists      | `theorem1_vacuous_polytopes`                |
| Theorem 1 (tropical)           | vacuous: no optimal algorithm exists      | `theorem1_vacuous_tropical`                 |
| Corollary 1                    | vacuous under the same mechanism          | `corollary1_vacuous`                        |
| Example 1                      | no optimal algorithm exists               | `example1_no_optimal`                       |
| Lemma 3 (all three bullets)    | false; true for genuine classes           | `lemma3_bullet{1,2,3}_false`, `cls_*`       |
| Lemma 4 = Supp. Prop. 7        | true but trivial (`h ≡ Θ`)                | `lemma4_as_stated`                          |
| Theorem 2 = Supp. Prop. 8      | false                                     | `theorem2_counterexample`                   |
| Corollary 2 = Supp. Prop. 9    | false                                     | `corollary2_counterexample`                 |
| Example 2 (with Corollary 2)   | vacuous: no optimal algorithm exists      | `singletons_no_optimal`                     |

New results used to explain the verdicts:

* `exists_optimal_iff_fip`: an optimal CL algorithm (Definition 5) exists **iff** `SAT_𝒬` has the
  finite intersection property.
* `same_state_common_point`, `run_ne_of_separating`, `run_injOn_separated`,
  `card_le_of_separated`: the correct memory constraint for (weakly) optimal algorithms.
* `clampAlg_weaklyOptimal`, `clampAlg_no_decisionOracle`, `clampAlg_not_perfectMemory`: even
  under the natural repair (weak optimality) Lemma 4 and perfect memory fail, in the setting of
  Examples 1–2 with `d = 1`.

Is the title correct? (`OptimalCL.Title`; under weak optimality)

| Claim in the title   | Verdict                                       | Lean                                     |
|----------------------|-----------------------------------------------|------------------------------------------|
| (non-vacuity)        | weakly optimal algorithms always exist        | `interAlg_weaklyOptimal`                 |
| "is NP-hard"         | true for clause tasks: they decide SAT        | `clauses_sat_iff`, `clauses_decide_sat`  |
| "has perfect memory" | true for expressive classes, up to O(log N) bits | `comparable_of_run_eq`, `two_pow_le_card_states`, `clauses_memory` |
| both together        | true for clause tasks                         | `title_clauses`                          |
| in general           | false: interval tasks need no memory          | `title_fails_intervals`, `jumpAlg`       |

Memory growth with the number of tasks `T` (`OptimalCL.Horizon`, clause tasks over `n` variables):

* `clauses_horizon_states`: a weakly optimal algorithm reaches `≥ C(2ⁿ, T)` states after `T` tasks;
  `clauses_horizon_bits`: `2^(n T) ≤ T^T · 2ⁿ · |ℐ|` for `T ≤ 2ⁿ`.
* `clauses_forced_forgetting`, `clauses_forced_forgetting_bits`: any CL algorithm with fewer states
  outputs an infeasible parameter on some satisfiable sequence of length `≤ T + 2ⁿ`.
-/
import OptimalCL.Theorem1
import OptimalCL.Intervals
import OptimalCL.Title
import OptimalCL.Horizon

namespace OptimalCL

/-! The following `#print axioms` commands document that no `sorry` is used: every result depends
only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). -/

#print axioms lemma1
#print axioms lemma1_converse
#print axioms exists_optimal_iff_fip
#print axioms lemma2_as_stated
#print axioms lemma2_repaired
#print axioms prop1_as_stated
#print axioms prop1_repaired
#print axioms prop2
#print axioms suppLemma1_if_fails
#print axioms theorem1_vacuous_polytopes
#print axioms theorem1_vacuous_tropical
#print axioms corollary1_vacuous
#print axioms example1_no_optimal
#print axioms lemma3_bullet1_false
#print axioms lemma3_bullet2_false
#print axioms lemma3_bullet3_false
#print axioms nested_optimal
#print axioms Setting.cls_mem_iff
#print axioms Setting.cls_disjoint
#print axioms Setting.cls_subset_or_disjoint
#print axioms lemma4_as_stated
#print axioms same_state_common_point
#print axioms run_ne_of_separating
#print axioms run_injOn_separated
#print axioms card_le_of_separated
#print axioms theorem2_counterexample
#print axioms corollary2_counterexample
#print axioms singletons_no_optimal
#print axioms intervals_no_optimal
#print axioms clampAlg_weaklyOptimal
#print axioms clampAlg_no_decisionOracle
#print axioms clampAlg_not_perfectMemory
#print axioms interAlg_weaklyOptimal
#print axioms clauses_sat_iff
#print axioms clauses_decide_sat
#print axioms comparable_of_run_eq
#print axioms choose_le_card_states
#print axioms two_pow_le_card_states
#print axioms clauses_expressive
#print axioms clauses_memory
#print axioms title_clauses
#print axioms title_fails_intervals
#print axioms pow_le_pow_mul_choose
#print axioms forgets_of_same_state
#print axioms SATseq_avoidAll
#print axioms clauses_horizon_injOn
#print axioms clauses_horizon_states
#print axioms clauses_horizon_card
#print axioms clauses_horizon_bits
#print axioms clauses_forced_forgetting
#print axioms clauses_forced_forgetting_bits
#print axioms not_weaklyOptimal_of_card_lt

end OptimalCL
