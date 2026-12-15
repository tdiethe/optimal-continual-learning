# Proof check: *Optimal Continual Learning has Perfect Memory and is NP-hard*

J. Knoblauch, H. Husain, T. Diethe. ICML 2020, PMLR 119.
<https://proceedings.mlr.press/v119/knoblauch20a.html> (arXiv: 2006.05188).

Every statement in the paper and its supplement was checked against the definitions as written, and
each verdict below is backed by a machine-checked Lean 4 / Mathlib proof in [`lean/`](lean/).
The Lean development contains no `sorry` and no custom axioms. `lean/OptimalCL/Summary.lean`
prints the axioms each result depends on; only Lean's standard `propext`, `Classical.choice` and
`Quot.sound` appear.

Numbering follows the PMLR main paper. "Supp." refers to the PMLR supplement. In the arXiv
version the appendix is merged into the paper and renumbered: Supp. Definitions 1–2 become
Definitions 12–13, Supp. Corollary 1 becomes Corollary 3, and Supp. Lemma 1 becomes Lemma 5.

---

## Summary

| Paper statement | Verdict | Lean |
|---|---|---|
| Lemma 1 (optimal CL ⇒ optimal Idealized CL), and its converse | ✅ correct | `lemma1`, `lemma1_converse`, `lemma1_iff` |
| Supp. Prop. 2 (optimal CL solves the optimisation problem) | ✅ correct | `prop2`, `prop2_idealized` |
| Supp. Prop. 1 (optimisation ⇒ decision) | ⚠️ the proof assumes its conclusion; repairable | `prop1_as_stated`, `prop1_repaired` |
| **Lemma 2** = Supp. Cor. 1 | ⚠️ true but trivial: the decision problem always has the same answer | `lemma2_as_stated`, `lemma2_repaired` |
| Supp. Lemma 1 (A.3), "iff" | ❌ the "if" direction is false | `suppLemma1_if_fails` |
| **Theorem 1** (polytopes / tropical hypersurfaces ⇒ NP-hard) | ❌ vacuous: under its hypotheses no optimal algorithm exists | `theorem1_vacuous_polytopes`, `theorem1_vacuous_tropical` |
| Corollary 1 | ❌ vacuous for the same reason | `corollary1_vacuous` |
| Example 1 (linear regression is an instance of Theorem 1) | ❌ no optimal algorithm exists; with the natural repair the problem is an LP, hence in P | `example1_no_optimal` |
| **Lemma 3** = Supp. Props. 5–6 (all three bullets) | ❌ false; true for genuine equivalence classes | `lemma3_bullet{1,2,3}_false`, `Setting.cls_*` |
| **Lemma 4** = Supp. Prop. 7 | ⚠️ true but trivial (`h ≡ Θ` works) | `lemma4_as_stated` |
| **Theorem 2** = Supp. Prop. 8 | ❌ false (counterexample) | `theorem2_counterexample` |
| **Corollary 2** = Supp. Prop. 9 | ❌ false (counterexample) | `corollary2_counterexample` |
| Example 2 (applies Corollary 2) | ❌ vacuous: no optimal algorithm exists | `singletons_no_optimal`, `intervals_no_optimal` |

**Root cause.** Definition 5(i) requires `θ_t ∈ SAT_{1:t}` for *every* finite task sequence
in `𝒬`, with no exception for the case `SAT_{1:t} = ∅`. Consequently:

> **Theorem (new, `exists_optimal_iff_fip`).** An optimal CL algorithm in the sense of
> Definition 5 exists **if and only if** `SAT_𝒬` has the *finite intersection property*: every
> finite intersection `SAT_{1:t}` of task solution sets is non-empty.

This breaks the hardness half of the paper. Whenever an optimal algorithm exists, every instance
of the decision problem in Lemma 2 has the answer "non-empty", so the problem is solved by a
constant function. When the hypotheses of Theorem 1, Corollary 1, Example 1 or Example 2 hold,
`SAT_𝒬` contains disjoint sets, so no optimal algorithm exists and those statements are about
an empty class.

The memory half has its own, independent problems: Lemma 3 is false as stated, and Theorem 2 and
Corollary 2 have counterexamples in which an optimal algorithm **does** exist.

**Is the title correct?** Not as a general claim, and not under the paper's definitions. Under
weak optimality (correctness only when `SAT_{1:t} ≠ ∅`), both halves hold for clause tasks over
`{0,1}ⁿ`: every weakly optimal algorithm decides SAT, and needs `2ⁿ − O(n)` bits of state. Both
fail for interval tasks. See [Is the title correct?](#is-the-title-correct) below.

---

## Formal setting

All formal objects live in `lean/OptimalCL/Basic.lean`.

* `Θ` is the parameter type. `P` is an abstract type standing for `𝒫(𝒳 × 𝒴)`; no proof in the
  paper uses any structure of `𝒫(𝒳 × 𝒴)`. The criterion is a predicate `C : Θ → P → Prop`, and
  `Q : Set P` is the class of admissible tasks.
* `SAT`, `SAT_𝒬`, `SAT_∩` and `SAT_{1:t}` (Definition 4) become `SAT`, `SATQ`, `SATcap` and
  `SATseq`. A task sequence is a `List P`.
* A CL algorithm (Definition 3) and an Idealized CL algorithm (Definition 6) are the same
  structure, `CLAlg Θ I X`, with `X = P` or `X = Set Θ`. It holds `Aθ`, `AI`, `θ₀` and `I₀`, and
  runs as `θ_t = Aθ(θ_{t-1}, I_{t-1}, x_t)` followed by `I_t = AI(θ_t, I_{t-1}, x_t)`.
* `Optimal` is Definition 5 verbatim: conditions (i) and (ii). `OptimalIdealized` is Definition 7.
* `WeaklyOptimal` is **not in the paper**. It is the repair that requires `θ_t ∈ SAT_{1:t}` only
  when `SAT_{1:t} ≠ ∅`.

---

## Section 4: Lemma 1 ✅

The proof sets `𝒜_θ(θ, I, SAT(P̂)) = Â_θ(θ, I, P̂)`, which is well defined by Definition 5(ii).
This is correct, and the converse ("the reverse is immediate") also holds. The forward direction
uses the axiom of choice to pick some `P̂ ∈ 𝒬` with `SAT(P̂) = A` (`CLAlg.idealize`).

Lemma 1 is a *logical* equivalence. Lemma 2 and Supp. Prop. 2 later use it to transfer
*computational* claims ("by virtue of Lemma 1, it suffices to show this for the idealized
algorithm"). That transfer would additionally need the maps `P̂ ↦ SAT(P̂)` and `A ↦ P̂` to be
efficiently computable, and the paper does not address this.

---

## Section 5.1: hardness

### Lemma 2, Supp. Props. 1–2 and Supp. Cor. 1 ⚠️

* **Supp. Prop. 2** (`prop2`) is correct and follows immediately from Definition 5(i).
* **Supp. Prop. 1**. The proof posits `f : SAT_𝒬 × SAT_∩ → Θ` with `f(A, B) ∈ A ∩ B` for *all*
  instances, then decides emptiness via `1(A, B) = 1` iff `f(A, B) ∉ ∅`. A total `f` of this kind
  exists only if every instance is non-empty (`prop1_as_stated`), and then the indicator is
  identically 1. The standard search-to-decision reduction needs a solver that is correct on
  feasible instances, *plus a membership test* (`prop1_repaired`).
* **Lemma 2 / Supp. Cor. 1** (`lemma2_as_stated`). For an optimal algorithm, `A ∩ B ≠ ∅` holds
  for **every** `A ∈ SAT_∩` and `B ∈ SAT_𝒬`. So the algorithm "solves" a decision problem whose
  answer never varies. The search-to-decision step ("finding an element in `A ∩ B` is at least as
  hard as determining whether `A ∩ B = ∅`") does not apply to a solver that is never run on an
  infeasible instance.
* **Repair** (`lemma2_repaired`). For a *weakly* optimal algorithm,
  `SAT_{1:t} ∩ SAT(P̂) ≠ ∅ ⇔ θ_{t+1} ∈ SAT_{1:t} ∩ SAT(P̂)`. Checking the right-hand side means
  evaluating `𝒞(θ_{t+1}, P̂_i)` for all past tasks, which requires access to the past.

### Theorem 1, Corollary 1, Example 1 ❌

Both families named in Theorem 1 contain two disjoint sets. Two distinct singletons are disjoint
polytopes, and in `ℝⁿ⁺¹` the tropical hypersurfaces of `max(x₀, 0)` and `max(x₀, 1)` are the
disjoint hyperplanes `x₀ = 0` and `x₀ = 1`. So if `SAT_𝒬 ⊇ S` or `SAT_∩ ⊇ S`, then `SAT_∩`
contains the empty set, and **no CL algorithm is optimal**:

* `theorem1_vacuous_polytopes`: any non-trivial real vector space, with polytopes taken as
  convex hulls of finite sets.
* `theorem1_vacuous_tropical`: tropical hypersurfaces in `ℝⁿ⁺¹`.
* `corollary1_vacuous`: any family containing two disjoint sets.
* `example1_no_optimal`: Example 1 exactly as stated, with linear models in `ℝᵈ` (`d ≥ 1`), the
  ε-tube criterion and `𝒬` the non-empty empirical measures. The one-point data sets `{(e₀, 0)}`
  and `{(e₀, 2ε+1)}` have disjoint solution sets.

The following complexity remarks are not formalised, because Mathlib has no theory of
NP-hardness.

1. **Polytopes.** Deciding whether two polytopes intersect is a linear-feasibility problem,
   whether they are given by facets (H-representation), by vertices (V-representation) or one of
   each, and is therefore solvable in polynomial time (Khachiyan 1979). Tiwary (2008a, 2008b)
   proves hardness of *computing* the facets or vertices of an intersection (or of a Minkowski
   sum) under mixed representations, not hardness of deciding emptiness. So Supp. Prop. 3 is
   incorrect for polytopes unless P = NP.
2. **Example 1 is in P.** With the repair, each step of optimal CL in Example 1 asks for a point
   in an intersection of slabs `|y − θᵀx| ≤ ε`, which is a linear program. Storing all past data
   and solving that LP gives a weakly optimal algorithm that runs in polynomial time. The
   alternative criterion `(1/n)Σ|y_i − θᵀx_i| ≤ ε` is also LP-representable. (Its solution set
   generally has up to `2ⁿ` facets, not "2d intersections of half-spaces" as the paper states.)
   The claim that "the optimal CL problem is NP-hard even for extremely simple models" therefore
   does not hold for Example 1 unless P = NP.
3. **Tropical hypersurfaces.** Theobald (2006) proves that deciding whether an intersection of
   tropical hypersurfaces is non-empty is NP-hard when the number of hypersurfaces is part of the
   input. Under the repair, and given efficient encodings of hypersurfaces as tasks and of
   parameters as outputs, the reduction in `lemma2_repaired` (run the algorithm, then test
   membership) shows that weakly optimal CL is NP-hard in that case. This is the one part of
   Theorem 1 that I expect to survive, but it needs those encoding assumptions to be stated.

### Supp. Lemma 1 (A.3) ❌ ("if" direction)

"A CL algorithm is optimal iff it solves the `T` optimisation instances." Solving the instances is
condition (i) only. Definition 5 also has condition (ii), and an algorithm can satisfy (i) while
violating (ii) (`suppLemma1_if_fails`). The "only if" direction is `prop2`.

---

## Section 5.2: memory

### Lemma 3 ❌

Definition 8 sets `E(θ) = ⋂{A ∈ SAT_𝒬 : θ ∈ A}`. The proof of Supp. Prop. 5 states: "`θ' ∈ E(θ)`
… In other words, `θ' ∈ A ⇔ θ ∈ A` for all `A ∈ SAT_𝒬`." Only `θ ∈ A ⇒ θ' ∈ A` follows,
because `θ'` may belong to *more* solution sets than `θ`. So `E(θ) = {θ' : S(θ) ⊆ S(θ')}` is an
up-set of a preorder, not an equivalence class.

**Counterexample** (`nested`). Let `Θ = {0, 1}` and `SAT_𝒬 = {Θ, {0}}` (two nested tasks).
Then `E(1) = Θ` and `E(0) = {0}`:

* Bullet 1 fails: `0 ∈ E(1)` but `E(1) ≠ E(0)` (`lemma3_bullet1_false`).
* Bullet 2 fails: `1 ∉ E(0)` but `E(0) ∩ E(1) = {0} ≠ ∅` (`lemma3_bullet2_false`).
* Bullet 3 fails: `E(1) = Θ` is neither inside `A = {0}` nor disjoint from it
  (`lemma3_bullet3_false`).

The setting admits an optimal algorithm, namely the constant `θ_t = 0` (`nested_optimal`), so
this counterexample is not a vacuity artefact. Nested solution sets are common: in Example 1, any
task whose ε-tube constraints imply another task's gives such a pair.

**What is true.** `θ' ∈ E(θ) ⇒ E(θ') ⊆ E(θ)` (`E_mono`); `θ ∈ A ⇒ E(θ) ⊆ A`
(`E_subset_of_mem`); and `E(θ) = E(θ') ⇔ θ' ∈ E(θ) ∧ θ ∈ E(θ')` (`E_eq_iff`).

**Repair.** All three bullets hold for the genuine classes
`[θ] = {θ' : ∀ A ∈ SAT_𝒬, θ' ∈ A ⇔ θ ∈ A}` (`cls_mem_iff`, `cls_disjoint`,
`cls_subset_or_disjoint`). Definitions 9–11 should then be restated in terms of `[θ]`.

### Lemma 4 ⚠️ (true but trivial)

By the finite intersection property, `SAT_{1:t} ∩ A ≠ ∅` and `A ≠ ∅` for every `A ∈ SAT_𝒬`. So
the constant map `h ≡ Θ` is a "Decision Problem Oracle set" at every step (`lemma4_as_stated`),
and Lemma 4 gives no memory lower bound.

The proof has two further steps that do not follow:

* The step "`𝒜(θ_t, I_t, A) ∉ ∅ ⇔ SAT_{1:t} ∩ A ≠ ∅`" compares a point with the empty set, so
  its left side is always true.
* The step "`g` will be constant in `A` (since `SAT_{1:t}` is)" does not follow from anything
  before it.

Under *weak* optimality Lemma 4 is genuinely false (`clampAlg_no_decisionOracle`, below).

### Theorem 2 ❌ and Corollary 2 ❌

**Counterexample** (`rays`, `jumpAlg` in `Memory.lean`). Let `Θ = 𝒬 = ℕ` and
`SAT(n) = [n, ∞)`. The algorithm carries no information (`ℐ = Unit`) and uses the rule

```
θ₀ = 0,    θ_t = θ_{t−1}       if n_t < θ_{t−1},
           θ_t = 2·n_t + 2      otherwise.
```

The following are all proved in Lean:

* `jumpAlg` is **optimal** (Definition 5, both conditions), since `θ_t > max_{i≤t} n_i`.
* `E(θ) = [θ, ∞) ∈ SAT_𝒬`, so Assumptions 3 and 4 hold.
* `h(θ, ·) = [θ, ∞)` satisfies the oracle property of Lemma 4, Assumption 1
  (`C_t ⊆ SAT_{1:t}`) and Assumption 2 (`C_t ⊆ C_{t−1}`).
* Minimal representations exist (for example `{0}`), and every one of them is non-empty.
* The histories `[a, a]` and `[a, a+1]` both end in state `(2a+2, ·)`, yet `a ∈ SAT_{1:2}` for
  the first and `a ∉ SAT_{1:2}` for the second. So no decoder `h` can satisfy
  `SAT_{1:t} ⊇ h(θ_t, I_t) ⊇ F ∩ SAT_{1:t}` for any non-empty `F`. This holds even if `h` may
  depend on `t`, because both histories have length 2.

Hence `jumpAlg` does **not** have perfect memory, whether Definition 11's "for some fixed but
arbitrary minimal representation" is read as "for all" or as "for some" (`theorem2_counterexample`,
`corollary2_counterexample`).

**Where the proofs fail.**

* *Supp. Prop. 8, necessity part.* The argument shows that `C̃_t \ {θ}` is not an oracle set with
  respect to the *intersection* `⋂_{i>t} A_i = E(θ)`. The oracle property only concerns single
  sets `A ∈ SAT_𝒬`, and `E(θ)` need not be one. The proof then concludes `C_t ⊇ F ∩ SAT_{1:t}`
  without a supporting step.
* *Supp. Prop. 9.* The proof turns `C_t ∩ E(θ) ≠ ∅` into `θ ∈ C_t`. That step is valid only when
  `E(θ) = {θ}`.
* More fundamentally, under Definition 5 the oracle property is trivial (Lemma 4 above), so it
  cannot force the state to carry any information.

**Example 2 is vacuous.** Its conclusion `E(θ) = {θ} ∈ SAT_𝒬` for all `θ` puts two disjoint
singletons in `SAT_𝒬`, so no optimal algorithm exists (`singletons_no_optimal`).

---

## What survives under the natural repair

Under weak optimality ("whenever `SAT_{1:t} ≠ ∅`, output a point in it"), the following are
proved in Lean.

* **Search ⇒ decision** works, given a membership test for the past constraints
  (`prop1_repaired`, `lemma2_repaired`).
* **A correct memory lower bound** (`same_state_common_point`, `run_ne_of_separating`,
  `run_injOn_separated`, `card_le_of_separated`). Suppose two histories `H` and `H'` lead to the
  same internal state. Then every continuation that is feasible after each of them is feasible
  after both simultaneously. So the state must distinguish `H` from `H'` whenever some single task
  meets `SAT(H)` and `SAT(H')` but not `SAT(H) ∩ SAT(H')`, and the state space must be at least
  as large as any family of pairwise-separated histories. Nested histories (`SAT(H') ⊆ SAT(H)`)
  are never separated, so an algorithm may always merge them. This is why `jumpAlg` above, where
  all solution sets form a chain, gets away with no memory.
* **Perfect memory is not necessary in general**, even in the setting of Examples 1–2 with
  `d = 1`, where tasks are closed intervals (`Intervals.lean`). The projection algorithm
  `θ_t = clamp(θ_{t−1}, [a_t, b_t])` is weakly optimal (`clampAlg_weaklyOptimal`). It keeps one
  real number of state and does O(1) work per task. Its state does not determine `SAT_{1:t}`:
  after `[0, 2]` and after `[0, 1]` it is in the same state. Accordingly it violates Lemma 4
  (`clampAlg_no_decisionOracle`) and perfect memory (`clampAlg_not_perfectMemory`), even though
  `E(θ) = {θ} ∈ SAT_𝒬` (`intervals_assumption4`), which is exactly the Example 2 condition.

The qualitative message, that avoiding forgetting in general requires remembering a lot about the
past, can be made rigorous. The correct version is the separation bound above: how much must be
remembered depends on how many pairwise-separated histories `SAT_𝒬` admits, not on the
equivalence-set and minimal-representation construction of Definitions 8–11.

---

## Is the title correct?

*Optimal continual learning has perfect memory and is NP-hard.*

**Short answer.** It is not correct as a statement about all task classes, and the paper's
arguments do not prove it under the paper's own definitions. Both halves are true, though, for a
natural task class under the repaired definition (weak optimality), and both are machine-checked
for that class in [`lean/OptimalCL/Title.lean`](lean/OptimalCL/Title.lean). A defensible title
would be: *optimal continual learning can require perfect memory and can be NP-hard, depending on
the task class.*

### Under the literal Definition 5

Neither half is established. Optimal algorithms exist only when `SAT_𝒬` has the finite
intersection property (`exists_optimal_iff_fip`). In that case the decision problem of Lemma 2
always has the answer "non-empty", and in the settings of Theorem 1, Corollary 1 and Examples 1–2
no optimal algorithm exists at all. On the memory side, Theorem 2 and Corollary 2 have a
counterexample with an optimal algorithm that keeps no memory (`theorem2_counterexample`).

### Under weak optimality

Weak optimality asks for `θ_t ∈ SAT_{1:t}` only when `SAT_{1:t} ≠ ∅`. Weakly optimal algorithms
exist for every task class: `interAlg` stores `SAT_{1:t}` and outputs a point of it
(`interAlg_weaklyOptimal`). So, unlike Theorem 1, statements about them are not vacuous.

**"is NP-hard": true for clause tasks, false in general.** Take `Θ = {0,1}ⁿ`, let each task be a
clause, and let `𝒞(θ, c) = 1` iff `θ` satisfies `c` (`clauses n`). Feed the clauses of a CNF
formula `φ` to *any* weakly optimal algorithm `𝒜` and evaluate `φ` at its last output:

> **Theorem (`clauses_decide_sat`).** `cnfEval (𝒜.run φ).1 φ = decide (φ is satisfiable)`.

So if the map `φ ↦ θ_T` of some weakly optimal algorithm were computable in polynomial time, SAT
would be in P. The extra work is one linear-time evaluation of `φ`. The same holds with tasks
restricted to 3-clauses. Theobald's result on tropical hypersurfaces gives a second NP-hard class
(not formalised). Hardness is not universal, though. For polytope tasks (Example 1),
`SAT_{1:t} ≠ ∅` is a linear-programming feasibility problem, solvable in polynomial time. For
interval tasks (Example 1 with `d = 1`) the clamp update `θ_t = clamp(θ_{t−1}, [a_t, b_t])` does
O(1) work per task (`clampAlg_weaklyOptimal`).

**"has perfect memory": true for expressive task classes, false in general.** Call a task class
*expressive* if every subset of `Θ` is `SAT_{1:t}` for some admissible task sequence
(`Setting.Expressive`). Clause tasks are expressive: a set `A` is cut out by one clause `x ≠ z`
for each `z ∉ A` (`clauses_expressive`).

> **Theorem (`comparable_of_run_eq`).** In an expressive setting, if two histories lead a weakly
> optimal algorithm to the same state `(θ_t, I_t)`, their solution sets are nested.
>
> **Theorem (`choose_le_card_states`, `two_pow_le_card_states`).** If moreover `|Θ| = N` is
> finite, every weakly optimal algorithm has at least `C(N, ⌊N/2⌋) ≥ 2ᴺ / (N + 1)` states.

*Proof idea.* If `SAT(H)` and `SAT(H')` are not nested, the continuation `G` with
`SAT(G) = SAT(H) Δ SAT(H')` is feasible after `H` and after `H'`, but `SAT(H) ∩ SAT(H') ∩ SAT(G) = ∅`.
So the two states must differ (`same_state_common_point`). The `⌊N/2⌋`-subsets of `Θ` form an
antichain, and `2ᴺ = Σ_k C(N, k) ≤ (N + 1) · C(N, ⌊N/2⌋)`.

So the information state carries at least `N − log₂(N (N + 1))` bits about the past. Storing
`SAT_{1:t}` exactly takes `N` bits, and `interAlg` does that. This is perfect memory up to
`O(log N)` bits. For clause tasks over `n` variables (`N = 2ⁿ`), every weakly optimal algorithm
satisfies `2^(2ⁿ) ≤ (2ⁿ + 1) · 2ⁿ · |ℐ|` (`clauses_memory`), so it needs at least `2ⁿ − 2n − 1`
bits of state. This is exponential in the size of a single task. The bound concerns information,
not computation: it holds for every weakly optimal algorithm, efficient or not.

**Memory after `T` tasks** (`lean/OptimalCL/Horizon.lean`). The histories of `T` clauses
`(x ≠ z)_{z ∈ Z}`, one for each `T`-set `Z` of assignments, have pairwise non-nested solution sets
`Θ \ Z`. So a weakly optimal algorithm reaches at least `C(2ⁿ, T)` distinct states after exactly
`T` tasks (`clauses_horizon_states`). For `T ≤ 2ⁿ` this gives `2^(nT) ≤ T^T · 2ⁿ · |ℐ|`, i.e. at
least `T (n − log₂ T) − n` bits of state (`clauses_horizon_bits`). Memory must therefore grow
linearly with the number of tasks. For `T ≤ 2^(n/2)`, replaying the tasks (about `T n log₂ 3`
bits) is optimal up to a constant factor. Conversely, *any* CL algorithm with fewer states, optimal or not, outputs an
infeasible parameter on some satisfiable sequence of at most `T + 2ⁿ` clauses
(`clauses_forced_forgetting`, `clauses_forced_forgetting_bits`). A fixed memory budget forces
forgetting.

The state need not determine `SAT_{1:t}` exactly, because nested histories may share a state (as
in `jumpAlg`). So the result is "perfect memory up to a chain", not Definition 11 verbatim.
Perfect memory is not universal either. Interval tasks admit a weakly optimal algorithm with no
information state (`title_fails_intervals`), and `rays` admits an optimal one
(`theorem2_counterexample`). Neither class is expressive.

**Both halves together.** `title_clauses` packages the three facts for clause tasks over `n`
variables: weakly optimal algorithms exist, each of them decides SAT, and each of them needs
`2ⁿ − O(n)` bits of memory.

| Claim in the title | Literal Definition 5 | Weak optimality |
|---|---|---|
| "is NP-hard" | not established (vacuous / trivial) | true for clause tasks (`clauses_decide_sat`); false for interval and polytope tasks |
| "has perfect memory" | false in general (`theorem2_counterexample`) | true up to `O(log N)` bits for expressive classes (`two_pow_le_card_states`, `clauses_memory`); false for intervals and rays |

---

## Scope of the formalisation

* **Not formalised:** NP-hardness itself, P vs NP, the results of Theobald and Tiwary, and LP
  being in P. Mathlib has no complexity-class library suited to this. The relevant reductions are
  formalised as plain logical statements (`prop1_repaired`, `lemma2_repaired`,
  `clauses_decide_sat`), and the complexity remarks above are marked as unverified mathematics.
* **Modelling choices** that could be contested, and why they do not affect the verdicts:
  * Tasks are an abstract type. The paper's proofs never use the structure of `𝒫(𝒳 × 𝒴)`, and
    Example 1 is formalised concretely with real-valued data.
  * Definition 11's quantifier over minimal representations is ambiguous. Both readings are
    refuted.
  * "Cover" in Definition 9 is read as `⋃ E(θ_i) = ⋃ SAT_𝒬`. The `rays` and `intervals`
    counterexamples do not depend on this choice: every minimal representation there is
    non-empty, respectively contains every real number.
  * Assumption 3 is read as "for every `θ` there is a finite sequence", following the wording of
    Theorem 2. The literal "there is one sequence for all `θ`" makes no sense.
