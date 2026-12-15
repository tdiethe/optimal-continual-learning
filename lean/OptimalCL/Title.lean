/-
# Is the title correct?

The paper's title claims that *optimal continual learning has perfect memory and is NP-hard*.
`OptimalCL.Hardness` and `OptimalCL.Memory` show that, under the paper's literal Definition 5,
neither half is established: optimal algorithms exist only under the finite intersection property,
the hardness results are vacuous, and Theorem 2 / Corollary 2 are false. This file answers the
question for the natural repair, *weak optimality* (`WeaklyOptimal`: be correct whenever the tasks
seen so far are jointly satisfiable).

## Answer

Neither half holds for every task class, and both hold for a natural one.

* **Weakly optimal algorithms always exist** (`interAlg_weaklyOptimal`), so, unlike Theorem 1,
  statements about them are not vacuous.
* **NP-hard: yes, for clause tasks.** With `Θ = {0,1}ⁿ` and each task a clause,
  feeding the clauses of a CNF formula `φ` to *any* weakly optimal algorithm and evaluating `φ` at
  the final output decides satisfiability of `φ` (`clauses_decide_sat`). So if some weakly optimal
  algorithm's map `φ ↦ θ_T` were computable in polynomial time, SAT would be in P. (The complexity
  statement itself is not formalised; the reduction is a single linear-time check.)
* **Perfect memory: yes, for every expressive task class.** If every subset of `Θ` is the solution
  set of some admissible task sequence (`Setting.Expressive`; clause tasks are expressive by
  `clauses_expressive`), then two histories leading a weakly optimal algorithm to the same state
  must have *nested* solution sets (`comparable_of_run_eq`). By Sperner's bound, a finite
  `Θ` with `N` points forces at least `C(N, ⌊N/2⌋) ≥ 2ᴺ / (N + 1)` states
  (`choose_le_card_states`, `two_pow_le_card_states`). That is, the state must carry at least
  `N - log₂(N (N + 1))` bits of information about the past tasks, against the `N` bits needed to
  store `SAT_{1:t}` exactly (which `interAlg` does). For clause tasks over `n` variables this is
  `2ⁿ - O(n)` bits (`clauses_memory`).
* **Neither half holds in general.** On closed intervals of `ℝ` the clamp algorithm is weakly
  optimal with no memory at all and constant work per step (`clampAlg_weaklyOptimal`), and on
  `rays` an optimal algorithm merges nested histories (`jumpAlg`). For polytope tasks (Example 1)
  feasibility is a linear program, which is in P.

A defensible version of the title is therefore: *optimal continual learning can require perfect
memory and can be NP-hard, depending on the task class.* `title_clauses` packages the three facts
for clause tasks.
-/
import OptimalCL.Intervals

namespace OptimalCL

universe u v w

variable {Θ : Type u} {P : Type v} {I : Type w}

open Setting CLAlg

/-! ### Weakly optimal algorithms exist -/

open Classical in
/-- The algorithm that stores the current solution set `SAT_{1:t}` as its information state and
outputs some point of `SAT_{1:t}` when there is one (and keeps its previous output otherwise). -/
noncomputable def interAlg (S : Setting Θ P) (θ₀ : Θ) : CLAlg Θ (Set Θ) P where
  Aθ θ A p := if h : (A ∩ S.SAT p).Nonempty then h.some else θ
  AI _ A p := A ∩ S.SAT p
  θ₀ := θ₀
  I₀ := Set.univ

theorem interAlg_run_snd (S : Setting Θ P) (θ₀ : Θ) (ps : List P) :
    ((interAlg S θ₀).run ps).2 = S.SATseq ps := by
  induction ps using List.reverseRecOn with
  | nil => simp [interAlg]
  | append_singleton ps p ih =>
    rw [run_concat, step_snd, ih, SATseq_concat]; rfl

/-- **Existence (new).** In every setting, weakly optimal CL algorithms exist: `interAlg` is one. -/
theorem interAlg_weaklyOptimal (S : Setting Θ P) (θ₀ : Θ) :
    WeaklyOptimal S (interAlg S θ₀) := by
  refine ⟨fun ps _ hne => ?_, fun θ' A p q _ _ hpq => ?_⟩
  · rcases List.eq_nil_or_concat ps with rfl | ⟨qs, p, rfl⟩
    · simp
    · rw [List.concat_eq_append, SATseq_concat] at hne ⊢
      rw [run_concat, step_fst, interAlg_run_snd]
      simp only [interAlg, hne, ↓reduceDIte]
      exact hne.some_mem
  · classical
    have key : ∀ B C : Set Θ, B = C →
        (if h : (A ∩ B).Nonempty then h.some else θ') =
          (if h : (A ∩ C).Nonempty then h.some else θ') := by
      rintro B C rfl; rfl
    exact ⟨key _ _ hpq, by simp [interAlg, hpq]⟩

/-- A weakly optimal algorithm *decides* feasibility: `SAT_{1:t} ≠ ∅` iff its output lies in
`SAT_{1:t}`. -/
theorem WeaklyOptimal.feasible_iff {S : Setting Θ P} {𝒜 : CLAlg Θ I P} (hw : WeaklyOptimal S 𝒜)
    {ps : List P} (hps : S.InQ ps) :
    (S.SATseq ps).Nonempty ↔ (𝒜.run ps).1 ∈ S.SATseq ps :=
  ⟨hw.1 ps hps, fun h => ⟨_, h⟩⟩

/-! ### Clause tasks -/

/-- A literal over `n` Boolean variables: `(i, b)` stands for `xᵢ = b`. -/
abbrev Literal (n : ℕ) := Fin n × Bool

/-- A clause: the disjunction of its literals. -/
abbrev Clause (n : ℕ) := List (Literal n)

/-- Evaluation of a clause at an assignment. -/
def Clause.eval {n : ℕ} (θ : Fin n → Bool) (c : Clause n) : Bool := c.any fun l => θ l.1 == l.2

/-- Evaluation of a CNF formula, given as a list of clauses (linear time). -/
def cnfEval {n : ℕ} (θ : Fin n → Bool) (φ : List (Clause n)) : Bool := φ.all (Clause.eval θ)

/-- **Clause tasks.** `Θ = {0,1}ⁿ`, each task is a clause `c`, and `𝒞(θ, c) = 1` iff `θ`
satisfies `c`. Every clause is admissible. -/
def clauses (n : ℕ) : Setting (Fin n → Bool) (Clause n) where
  C θ c := Clause.eval θ c = true
  Q := Set.univ

theorem clauses_InQ {n : ℕ} (φ : List (Clause n)) : (clauses n).InQ φ := fun _ _ => trivial

theorem mem_clauses_SATseq {n : ℕ} {θ : Fin n → Bool} {φ : List (Clause n)} :
    θ ∈ (clauses n).SATseq φ ↔ cnfEval θ φ = true := by
  simp [cnfEval, clauses, List.all_eq_true]

/-- **SAT reduces to weakly optimal CL (new).** Feed the clauses of `φ` to a weakly optimal CL
algorithm: `φ` is satisfiable iff the final output satisfies `φ`. -/
theorem clauses_sat_iff {n : ℕ} {𝒜 : CLAlg (Fin n → Bool) I (Clause n)}
    (hw : WeaklyOptimal (clauses n) 𝒜) (φ : List (Clause n)) :
    (∃ θ, cnfEval θ φ = true) ↔ cnfEval (𝒜.run φ).1 φ = true := by
  have := hw.feasible_iff (clauses_InQ φ)
  simpa only [Set.Nonempty, mem_clauses_SATseq] using this

/-- **SAT reduces to weakly optimal CL, as a decision procedure (new).** The SAT decision function
factors through any weakly optimal CL algorithm followed by a linear-time evaluation. Hence if
`φ ↦ (𝒜.run φ).1` were computable in polynomial time for some weakly optimal `𝒜`, SAT would be
in P: weakly optimal CL on clause tasks is NP-hard. -/
theorem clauses_decide_sat {n : ℕ} {𝒜 : CLAlg (Fin n → Bool) I (Clause n)}
    (hw : WeaklyOptimal (clauses n) 𝒜) (φ : List (Clause n)) :
    cnfEval (𝒜.run φ).1 φ = decide (∃ θ, cnfEval θ φ = true) := by
  by_cases hs : ∃ θ, cnfEval θ φ = true
  · rw [decide_eq_true hs]; exact (clauses_sat_iff hw φ).1 hs
  · rw [decide_eq_false hs, Bool.eq_false_iff]
    exact fun h => hs ((clauses_sat_iff hw φ).2 h)

/-! ### Perfect memory in expressive settings -/

/-- A setting is *expressive* if every subset of `Θ` is the solution set of some admissible task
sequence. -/
def Setting.Expressive (S : Setting Θ P) : Prop :=
  ∀ A : Set Θ, ∃ H : List P, S.InQ H ∧ S.SATseq H = A

section expressive

variable {S : Setting Θ P} {𝒜 : CLAlg Θ I P}

/-- **Memory, qualitatively (new).** In an expressive setting, if two admissible histories lead a
weakly optimal algorithm to the same state, their solution sets are nested. In other words the
state determines `SAT_{1:t}` up to a chain. (Nested histories genuinely can share a state; see
`jumpAlg`.) -/
theorem comparable_of_run_eq (hS : S.Expressive) (hw : WeaklyOptimal S 𝒜) {H H' : List P}
    (hH : S.InQ H) (hH' : S.InQ H') (hs : 𝒜.run H = 𝒜.run H') :
    S.SATseq H ⊆ S.SATseq H' ∨ S.SATseq H' ⊆ S.SATseq H := by
  by_contra hc
  rw [not_or, Set.not_subset, Set.not_subset] at hc
  obtain ⟨⟨x, hxH, hxH'⟩, ⟨y, hyH', hyH⟩⟩ := hc
  obtain ⟨G, hG, hGeq⟩ := hS ((S.SATseq H \ S.SATseq H') ∪ (S.SATseq H' \ S.SATseq H))
  obtain ⟨z, ⟨hz, hz'⟩, hzG⟩ := same_state_common_point hw hH hH' hG hs
    ⟨x, by rw [SATseq_append, hGeq]; exact ⟨hxH, Or.inl ⟨hxH, hxH'⟩⟩⟩
    ⟨y, by rw [SATseq_append, hGeq]; exact ⟨hyH', Or.inr ⟨hyH', hyH⟩⟩⟩
  rw [hGeq] at hzG
  rcases hzG with ⟨_, h⟩ | ⟨_, h⟩
  exacts [h hz', h hz]

/-- **Memory, quantitatively (new).** In an expressive setting with `N = |Θ|` finite, every weakly
optimal algorithm has at least `C(N, ⌊N/2⌋)` states `(θ, I)`: the `⌊N/2⌋`-subsets of `Θ` form an
antichain, so by `comparable_of_run_eq` histories realising them must lead to distinct states. -/
theorem choose_le_card_states [Fintype Θ] [Fintype I] (hS : S.Expressive)
    (hw : WeaklyOptimal S 𝒜) :
    (Fintype.card Θ).choose (Fintype.card Θ / 2) ≤ Fintype.card (Θ × I) := by
  classical
  have hS' := hS
  choose hist hQ hSAT using hS'
  let f : Finset Θ → Θ × I := fun A => 𝒜.run (hist (A : Set Θ))
  have hinj : Set.InjOn f
      (Finset.powersetCard (Fintype.card Θ / 2) (Finset.univ : Finset Θ) : Set (Finset Θ)) := by
    intro A hA B hB hAB
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hA hB
    have h := comparable_of_run_eq hS hw (hQ _) (hQ _) hAB
    rw [hSAT, hSAT, Finset.coe_subset, Finset.coe_subset] at h
    rcases h with h | h
    · exact Finset.eq_of_subset_of_card_le h (by rw [hA.2, hB.2])
    · exact (Finset.eq_of_subset_of_card_le h (by rw [hA.2, hB.2])).symm
  have := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) hinj
  simpa [Finset.card_powersetCard] using this

/-- **Memory, in bits (new).** In an expressive setting with `N = |Θ|` finite, every weakly optimal
algorithm has at least `2ᴺ / (N + 1)` states; with `|Θ| = N` this leaves at least
`N - log₂(N (N + 1))` bits for the information state `I`. Storing `SAT_{1:t}` itself takes `N` bits
(`interAlg`, with `|Set Θ| = 2ᴺ`), so this is perfect memory up to `O(log N)` bits. -/
theorem two_pow_le_card_states [Fintype Θ] [Fintype I] (hS : S.Expressive)
    (hw : WeaklyOptimal S 𝒜) :
    2 ^ Fintype.card Θ ≤ (Fintype.card Θ + 1) * Fintype.card (Θ × I) := by
  set N := Fintype.card Θ
  calc 2 ^ N = ∑ i ∈ Finset.range (N + 1), N.choose i := (Nat.sum_range_choose N).symm
    _ ≤ ∑ _i ∈ Finset.range (N + 1), N.choose (N / 2) :=
      Finset.sum_le_sum fun i _ => Nat.choose_le_middle i N
    _ = (N + 1) * N.choose (N / 2) := by simp
    _ ≤ (N + 1) * Fintype.card (Θ × I) :=
      Nat.mul_le_mul_left _ (choose_le_card_states hS hw)

end expressive

/-- The clause `x ≠ z`, i.e. `⋁ᵢ (xᵢ = ¬zᵢ)`. -/
def avoid {n : ℕ} (z : Fin n → Bool) : Clause n := List.ofFn fun i => (i, !z i)

theorem avoid_eval {n : ℕ} (θ z : Fin n → Bool) : Clause.eval θ (avoid z) = true ↔ θ ≠ z := by
  simp only [Clause.eval, avoid, List.any_eq_true, List.mem_ofFn, beq_iff_eq, ne_eq, funext_iff,
    not_forall]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, h⟩; exact ⟨i, by cases hθ : θ i <;> cases hz : z i <;> simp_all⟩
  · rintro ⟨i, h⟩; exact ⟨_, ⟨i, rfl⟩, by cases hθ : θ i <;> cases hz : z i <;> simp_all⟩

/-- Clause tasks are expressive: every set of assignments is the solution set of a CNF formula
(one clause `x ≠ z` per excluded assignment `z`). -/
theorem clauses_expressive (n : ℕ) : (clauses n).Expressive := by
  classical
  intro A
  refine ⟨(Finset.univ.filter (· ∉ A)).toList.map avoid, clauses_InQ _, ?_⟩
  ext θ
  simp only [mem_SATseq, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
    true_and, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h; by_contra hθ; exact (avoid_eval θ θ).1 (h θ hθ) rfl
  · intro hθ z hz; exact (avoid_eval θ z).2 fun e => hz (e ▸ hθ)

/-- **Perfect memory for clause tasks (new).** Every weakly optimal algorithm on clause tasks over
`n` variables satisfies `2^(2ⁿ) ≤ (2ⁿ + 1) · 2ⁿ · |ℐ|`: its information state carries at least
`2ⁿ - O(n)` bits, against the `2ⁿ` bits needed to store `SAT_{1:t}` exactly. -/
theorem clauses_memory {n : ℕ} [Fintype I] {𝒜 : CLAlg (Fin n → Bool) I (Clause n)}
    (hw : WeaklyOptimal (clauses n) 𝒜) :
    2 ^ 2 ^ n ≤ (2 ^ n + 1) * (2 ^ n * Fintype.card I) := by
  simpa [Fintype.card_prod, Fintype.card_fun] using
    two_pow_le_card_states (clauses_expressive n) hw

/-- **The title, for clause tasks (new).** For clause tasks over `n` Boolean variables, under weak
optimality:
1. weakly optimal CL algorithms exist;
2. each of them is a SAT solver: evaluating `φ` at the last output decides satisfiability of `φ`;
3. each of them has (almost) perfect memory: `2^(2ⁿ) ≤ (2ⁿ + 1) · 2ⁿ · |ℐ|`. -/
theorem title_clauses (n : ℕ) :
    (∃ 𝒜 : CLAlg (Fin n → Bool) (Set (Fin n → Bool)) (Clause n), WeaklyOptimal (clauses n) 𝒜) ∧
    (∀ (I : Type w) (𝒜 : CLAlg (Fin n → Bool) I (Clause n)), WeaklyOptimal (clauses n) 𝒜 →
      ∀ φ, cnfEval (𝒜.run φ).1 φ = decide (∃ θ, cnfEval θ φ = true)) ∧
    (∀ (I : Type w) [Fintype I] (𝒜 : CLAlg (Fin n → Bool) I (Clause n)),
      WeaklyOptimal (clauses n) 𝒜 → 2 ^ 2 ^ n ≤ (2 ^ n + 1) * (2 ^ n * Fintype.card I)) :=
  ⟨⟨_, interAlg_weaklyOptimal _ fun _ => false⟩, fun _ _ hw => clauses_decide_sat hw,
    fun _ _ _ hw => clauses_memory hw⟩

/-- **The title fails for other task classes.** On closed intervals of `ℝ` (an instance of
Example 1 with `d = 1`), there is a weakly optimal algorithm with no information state at all
(`ℐ = Unit`); each of its updates is a single clamp. -/
theorem title_fails_intervals :
    ∃ 𝒜 : CLAlg ℝ Unit (ℝ × ℝ), WeaklyOptimal intervals 𝒜 :=
  ⟨_, clampAlg_weaklyOptimal⟩

end OptimalCL
