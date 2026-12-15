# optimal-continual-learning

A machine-checked proof audit of

> J. Knoblauch, H. Husain, T. Diethe. **Optimal Continual Learning has Perfect Memory and is
> NP-hard.** ICML 2020, PMLR 119. <https://proceedings.mlr.press/v119/knoblauch20a.html>

* [`PROOF_CHECK.md`](PROOF_CHECK.md): claim-by-claim verdicts, counterexamples and repairs.
* [`lean/`](lean/): Lean 4 / Mathlib formalisation that backs every verdict.
* [`note/optimal-cl-note.pdf`](note/optimal-cl-note.pdf) ([LaTeX source](note/optimal-cl-note.tex)):
  a self-contained note on the changes, the answer to "is the title correct?", practical
  implications for continual learning, and suggested corrections to the paper.

## Headline findings

1. Definition 5 forces the finite intersection property. An optimal CL algorithm exists **iff**
   every finite intersection of task solution sets is non-empty (`exists_optimal_iff_fip`).
2. As a result, the decision problem in Lemma 2 always has the same answer, and Theorem 1,
   Corollary 1 and Examples 1–2 are **vacuous**: their hypotheses rule out every optimal
   algorithm.
3. Lemma 3 is **false** as stated (`E(θ)` is an up-set, not an equivalence class). It holds for
   the genuine equivalence classes.
4. Theorem 2 and Corollary 2 are **false**. There is an optimal algorithm on `ℕ`-rays that
   satisfies all their assumptions and does not have perfect memory.
5. What survives: Lemma 1, Supp. Prop. 2, a repaired search-to-decision reduction, and a correct
   memory lower bound for "weakly" optimal algorithms (`run_injOn_separated`).
6. **Is the title correct?** Not as a general claim, and not under the paper's definitions.
   Under weak optimality (correctness only when the tasks so far are jointly satisfiable),
   weakly optimal algorithms always exist, and for clause tasks over `{0,1}ⁿ` both halves hold:
   every weakly optimal algorithm decides SAT (`clauses_decide_sat`), and every one needs
   `2ⁿ − O(n)` bits of state (`clauses_memory`). More generally, whenever every subset of a finite
   `Θ` is a feasible set, the state must carry all but `O(log |Θ|)` bits of `SAT_{1:t}`
   (`two_pow_le_card_states`). Both halves fail for interval tasks, which a memoryless clamp
   update handles (`title_fails_intervals`). See
   [Is the title correct?](PROOF_CHECK.md#is-the-title-correct).

## Building

```bash
cd lean
lake exe cache get   # download prebuilt Mathlib
lake build           # checks every proof; Summary.lean prints the axioms used
```

To rebuild the note: `cd note && latexmk -pdf optimal-cl-note.tex`.

The toolchain is pinned to Lean `v4.36.0` and Mathlib `v4.36.0` (see `lean/lean-toolchain` and
`lean/lakefile.toml`).

| File | Contents |
|---|---|
| `OptimalCL/Basic.lean` | Definitions 3–7: settings, `SAT`, `SAT_𝒬`, `SAT_∩`, CL algorithms, optimality |
| `OptimalCL/Lemma1.lean` | Lemma 1 and its converse |
| `OptimalCL/Hardness.lean` | Lemma 2, Supp. Props. 1–2, Supp. Lemma 1, existence ⇔ finite intersection property |
| `OptimalCL/Theorem1.lean` | Theorem 1 (polytopes, tropical hypersurfaces), Corollary 1, Example 1 |
| `OptimalCL/Equivalence.lean` | Definition 8, Lemma 3 counterexample, repaired equivalence classes |
| `OptimalCL/Memory.lean` | Definitions 9–11, Lemma 4, Theorem 2 and Corollary 2 counterexample, separation bound |
| `OptimalCL/Intervals.lean` | 1-D interval tasks: a memoryless weakly optimal algorithm |
| `OptimalCL/Title.lean` | Is the title correct? SAT reduction and perfect-memory bound for clause tasks |
| `OptimalCL/Horizon.lean` | Memory after `T` tasks; a fixed memory budget forces forgetting |
| `OptimalCL/Summary.lean` | Verdict table and `#print axioms` for every main result |
