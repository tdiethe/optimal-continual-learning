/-
# One-dimensional interval tasks: what survives the natural repair?

The obvious repair of Definition 5 is *weak* optimality (`θ_t ∈ SAT_{1:t}` whenever
`SAT_{1:t} ≠ ∅`). This file shows that, even after this repair, the perfect-memory results do not
hold in general, using the simplest instance of Example 1: `d = 1`, where every task's solution set
is a closed interval. (For the intercept-only model `x_i = 1`, `SAT(P̂) = [max_i y_i − ε, min_i y_i + ε]`.)

* No CL algorithm is optimal in the sense of Definition 5 (`intervals_no_optimal`).
* `E(θ) = {θ} ∈ SAT_𝒬` for every `θ`: this is exactly the condition of Corollary 2 established in
  Example 2 (`intervals_E`, `intervals_assumption4`), and the only minimal representation is `F = ℝ`.
* The memoryless *projection* algorithm `θ_t = clamp(θ_{t-1}, SAT_t)` is weakly optimal
  (`clampAlg_weaklyOptimal`) — one real number of state, O(1) work per task.
* For it, Lemma 4 fails (`clampAlg_no_decisionOracle`) and perfect memory fails
  (`clampAlg_not_perfectMemory`): its state does not determine `SAT_{1:t}`.

So "optimal CL requires perfect memory" is not a consequence of avoiding catastrophic forgetting
per se; it depends on the geometry of `SAT_𝒬`. (`same_state_common_point` in `OptimalCL.Memory`
gives the correct general constraint; on intervals it is harmless by one-dimensional Helly.)
-/
import OptimalCL.Memory

namespace OptimalCL

universe w

variable {I : Type w}

open Setting CLAlg

/-- Tasks are pairs `(a, b)`, `a ≤ b`, with `SAT(a, b) = [a, b] ⊆ ℝ`. -/
def intervals : Setting ℝ (ℝ × ℝ) where
  C θ p := p.1 ≤ θ ∧ θ ≤ p.2
  Q := {p | p.1 ≤ p.2}

theorem intervals_SAT (p : ℝ × ℝ) : intervals.SAT p = Set.Icc p.1 p.2 := by
  ext; simp [intervals, SAT]

theorem intervals_mem_Q {a b : ℝ} (h : a ≤ b) : (a, b) ∈ intervals.Q := h

/-- No CL algorithm is optimal (Definition 5) on interval tasks: `[0,0] ∩ [1,1] = ∅`. -/
theorem intervals_no_optimal (𝒜 : CLAlg ℝ I (ℝ × ℝ)) : ¬ Optimal intervals 𝒜 :=
  not_optimal_of_disjoint
    (SATQ_subset_SATcap (SAT_mem_SATQ (p := ((0 : ℝ), (0 : ℝ))) (intervals_mem_Q le_rfl)))
    (SATQ_subset_SATcap (SAT_mem_SATQ (p := ((1 : ℝ), (1 : ℝ))) (intervals_mem_Q le_rfl)))
    (by rw [intervals_SAT, intervals_SAT]; simp) 𝒜

/-- Equivalence sets are singletons. -/
theorem intervals_E (θ : ℝ) : intervals.E θ = {θ} := by
  apply Set.Subset.antisymm
  · have := E_subset_of_mem (S := intervals) (θ := θ)
      (SAT_mem_SATQ (p := (θ, θ)) (intervals_mem_Q le_rfl)) (by simp [intervals])
    rwa [intervals_SAT, Set.Icc_self] at this
  · rintro x rfl; exact mem_E_self x

/-- The hypothesis of Corollary 2 (Example 2's `E(θ) = {θ} ∈ SAT_𝒬`) holds. -/
theorem intervals_assumption4 : intervals.Assumption4 := fun θ => by
  rw [intervals_E]
  exact ⟨(θ, θ), intervals_mem_Q le_rfl, by rw [intervals_SAT, Set.Icc_self]⟩

/-- Every minimal representation contains every real number (in fact it is all of `ℝ`). -/
theorem intervals_minimalRepresentation_mem {F : Set ℝ}
    (hF : intervals.IsMinimalRepresentation F) (x : ℝ) : x ∈ F := by
  obtain ⟨ι, c, f, hf, rfl⟩ := hF
  have hx : x ∈ ⋃₀ intervals.SATQ :=
    ⟨_, SAT_mem_SATQ (p := (x, x)) (intervals_mem_Q le_rfl), by simp [intervals]⟩
  rw [← c.cover] at hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
  have h1 := hf i
  rw [intervals_E] at hi h1
  exact ⟨i, h1.trans hi.symm⟩

theorem intervals_minimalRepresentation_univ : intervals.IsMinimalRepresentation Set.univ := by
  refine ⟨ℝ, ⟨id, ?_, fun i j hij => ?_⟩, id, fun i => by simp [intervals_E], by simp⟩
  · apply Set.Subset.antisymm
    · intro x _
      exact ⟨_, SAT_mem_SATQ (p := (x, x)) (intervals_mem_Q le_rfl), by simp [intervals]⟩
    · intro x _; exact Set.mem_iUnion.2 ⟨x, by simp [intervals_E]⟩
  · simpa [intervals_E] using hij

/-- The projection ("clamp") algorithm: no information state, `θ_t = max(a_t, min(θ_{t-1}, b_t))`. -/
noncomputable def clampAlg : CLAlg ℝ Unit (ℝ × ℝ) where
  Aθ θ _ p := max p.1 (min θ p.2)
  AI _ _ _ := ()
  θ₀ := 0
  I₀ := ()

/-- Invariant of the clamp algorithm: whenever the tasks seen so far have a common solution, the
current parameter is one of them. (One-dimensional Helly / projection argument.) -/
theorem clampAlg_invariant (ps : List (ℝ × ℝ)) :
    (intervals.SATseq ps).Nonempty → (clampAlg.run ps).1 ∈ intervals.SATseq ps := by
  induction ps using List.reverseRecOn with
  | nil => simp
  | append_singleton ps p ih =>
    intro hne
    obtain ⟨x, hx⟩ := hne
    rw [SATseq_concat] at hx
    have hθ := ih ⟨x, hx.1⟩
    obtain ⟨hpa, hpb⟩ := hx.2
    rw [run_concat, step_fst, SATseq_concat]
    set θ := (clampAlg.run ps).1
    have hb : max p.1 (min θ p.2) ≤ p.2 := max_le (hpa.trans hpb) (min_le_right _ _)
    refine ⟨fun q hq => ?_, le_max_left _ _, hb⟩
    obtain ⟨hθa, hθb⟩ := hθ q hq
    obtain ⟨hxa, hxb⟩ := hx.1 q hq
    exact ⟨le_max_of_le_right (le_min hθa (hxa.trans hpb)),
      max_le (hpa.trans hxb) ((min_le_left _ _).trans hθb)⟩

/-- **The clamp algorithm is weakly optimal** on interval tasks. -/
theorem clampAlg_weaklyOptimal : WeaklyOptimal intervals clampAlg := by
  refine ⟨fun ps _ => clampAlg_invariant ps, fun θ' I' p q hp _ hpq => ?_⟩
  rw [intervals_SAT, intervals_SAT] at hpq
  obtain ⟨h1, h2⟩ := (Set.Icc_eq_Icc_iff hp).1 hpq
  exact ⟨by simp [clampAlg, h1, h2], rfl⟩

theorem clampAlg_run_02 : clampAlg.run [((0 : ℝ), (2 : ℝ))] = (0, ()) := by
  simp [CLAlg.run, CLAlg.runFrom, CLAlg.step, clampAlg]

theorem clampAlg_run_01 : clampAlg.run [((0 : ℝ), (1 : ℝ))] = (0, ()) := by
  simp [CLAlg.run, CLAlg.runFrom, CLAlg.step, clampAlg]

/-- **Lemma 4 fails under weak optimality.** After `[0,2]` and after `[0,1]` the clamp algorithm is
in the same state, but the next task `[2,3]` is compatible with the first history only. -/
theorem clampAlg_no_decisionOracle (h : ℝ → Unit → Set ℝ) :
    ¬ IsDecisionOracle intervals clampAlg h := by
  intro hh
  have hA : intervals.SAT ((2 : ℝ), (3 : ℝ)) ∈ intervals.SATQ :=
    SAT_mem_SATQ (intervals_mem_Q (by norm_num))
  have e1 := hh [((0 : ℝ), (2 : ℝ))] (by simp [InQ, intervals]) _ hA
  have e2 := hh [((0 : ℝ), (1 : ℝ))] (by simp [InQ, intervals]) _ hA
  rw [clampAlg_run_02] at e1
  rw [clampAlg_run_01] at e2
  have h2 : intervals.SATseq [((0 : ℝ), (1 : ℝ))] ∩ intervals.SAT ((2 : ℝ), (3 : ℝ)) = ∅ := by
    ext x; simp only [SATseq_singleton, intervals_SAT, Set.mem_inter_iff, Set.mem_Icc,
      Set.mem_empty_iff_false, iff_false]
    intro hx; linarith [hx.1.2, hx.2.1]
  have h1 := e1.1 (e2.2 h2)
  have : (2 : ℝ) ∈ intervals.SATseq [((0 : ℝ), (2 : ℝ))] ∩ intervals.SAT ((2 : ℝ), (3 : ℝ)) := by
    simp [intervals]; norm_num
  rw [h1] at this
  exact this

/-- **No perfect memory**, for every minimal representation (and there is one, `F = ℝ`). -/
theorem clampAlg_not_perfectMemory :
    ¬ HasPerfectMemory intervals clampAlg ∧ ¬ HasPerfectMemory' intervals clampAlg := by
  have key : ∀ F, intervals.IsMinimalRepresentation F → ¬ PerfectMemoryWith intervals clampAlg F := by
    rintro F hF ⟨h, hh⟩
    have h1 := (hh [((0 : ℝ), (2 : ℝ))] (by simp) (by simp [InQ, intervals])).2
    have h2 := (hh [((0 : ℝ), (1 : ℝ))] (by simp) (by simp [InQ, intervals])).1
    rw [clampAlg_run_02] at h1
    rw [clampAlg_run_01] at h2
    have : (2 : ℝ) ∈ intervals.SATseq [((0 : ℝ), (1 : ℝ))] :=
      h2 (h1 ⟨intervals_minimalRepresentation_mem hF 2, by simp [intervals]⟩)
    simp [intervals] at this
  exact ⟨fun h => key _ intervals_minimalRepresentation_univ (h _ intervals_minimalRepresentation_univ),
    fun ⟨F, hF, h⟩ => key F hF h⟩

end OptimalCL
