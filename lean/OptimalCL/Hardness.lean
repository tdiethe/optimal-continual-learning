/-
# Section 5.1 / Supplement A: the decision problem behind Lemma 2

Paper statements checked here:

* **Supp. Definition 1** – optimal Idealized CL optimisation / decision problems.
* **Supp. Proposition 1** – optimisation solves decision.
* **Supp. Proposition 2** – an optimal CL algorithm solves the optimisation problem.
* **Supp. Corollary 1 = Lemma 2** – an optimal CL algorithm "can solve" the decision problem
  "is `A ∩ B = ∅` for `A ∈ SAT_∩`, `B ∈ SAT_𝒬`?".
* **Supp. Lemma 1 (A.3)** – optimal iff it solves the `T` optimisation instances.

## Main finding

Definition 5(i) demands `θ_t ∈ SAT_{1:t}` for *every* finite task sequence in `𝒬`, with no proviso
for the case `SAT_{1:t} = ∅`. Hence (`Optimal.fip`) the existence of an optimal CL algorithm
forces the **finite intersection property** of `SAT_𝒬`, and conversely (`exists_optimal_iff_fip`)
the finite intersection property is *sufficient* for an optimal CL algorithm to exist.

Consequently, whenever an optimal CL algorithm exists, *every* instance of the decision problem of
Lemma 2 is a "non-empty" instance (`lemma2_as_stated`): the problem is decided by the constant
function. Lemma 2 is therefore true but carries no computational content, and the hardness claimed
in Theorem 1 cannot be inherited from it (see `OptimalCL.Theorem1`). The flaw is visible in the
proof of Supp. Proposition 1: it assumes a solver `f` with `f(A, B) ∈ A ∩ B` for *all* `A, B`, which
already presupposes `A ∩ B ≠ ∅` for all instances (`prop1_as_stated`).

We also prove the natural repair (`prop1_repaired`, `lemma2_repaired`): under *weak* optimality,
a solver together with a membership test for `A ∩ B` decides emptiness.
-/
import OptimalCL.Lemma1

namespace OptimalCL

universe u v w

variable {Θ : Type u} {P : Type v} {I : Type w}

open Setting CLAlg

namespace Setting

/-- Finite intersection property of the task class: every finite task sequence from `𝒬` has a
common satisfying parameter (`ps = []` says `Θ` is non-empty). -/
def FIP (S : Setting Θ P) : Prop := ∀ ps : List P, S.InQ ps → (S.SATseq ps).Nonempty

theorem FIP.nonempty_of_mem_SATcap {S : Setting Θ P} (h : S.FIP) {B : Set Θ}
    (hB : B ∈ S.SATcap) : B.Nonempty := by
  obtain ⟨ps, -, hps, rfl⟩ := mem_SATcap_iff.1 hB
  exact h ps hps

/-- The finite intersection property, phrased with `SAT_∩`. -/
theorem fip_iff (S : Setting Θ P) :
    S.FIP ↔ Nonempty Θ ∧ ∀ B ∈ S.SATcap, B.Nonempty := by
  refine ⟨fun h => ⟨?_, fun B hB => h.nonempty_of_mem_SATcap hB⟩, fun ⟨hΘ, h⟩ ps hps => ?_⟩
  · obtain ⟨θ, -⟩ := h [] (by simp); exact ⟨θ⟩
  · rcases ps with _ | ⟨p, ps⟩
    · obtain ⟨θ⟩ := hΘ; exact ⟨θ, by simp⟩
    · exact h _ (SATseq_mem_SATcap (by simp) hps)

end Setting

section literal

variable {S : Setting Θ P} {𝒜 : CLAlg Θ I P}

/-- **Key observation.** An optimal CL algorithm (Definition 5) can only exist if `SAT_𝒬` has the
finite intersection property: the output `θ_t` *witnesses* `SAT_{1:t} ≠ ∅`. -/
theorem Optimal.fip (h : Optimal S 𝒜) : S.FIP := fun ps hps => ⟨_, h.1 ps hps⟩

theorem Optimal.nonempty_of_mem_SATcap (h : Optimal S 𝒜) {B : Set Θ} (hB : B ∈ S.SATcap) :
    B.Nonempty := h.fip.nonempty_of_mem_SATcap hB

/-- **Lemma 2 / Supp. Corollary 1, as stated.** For an optimal CL algorithm the decision problem
"`A ∩ B = ∅`?" (`A ∈ SAT_∩`, `B ∈ SAT_𝒬`) has the answer *no* on every instance, i.e. it is solved
by a constant function. -/
theorem lemma2_as_stated (h : Optimal S 𝒜) :
    ∀ A ∈ S.SATcap, ∀ B ∈ S.SATQ, (A ∩ B).Nonempty := fun _ hA _ hB =>
  h.nonempty_of_mem_SATcap (inter_mem_SATcap hA (SATQ_subset_SATcap hB))

/-- Same statement with the roles of Supp. Definition 1 (`A ∈ SAT_𝒬`, `B ∈ SAT_∩`). -/
theorem lemma2_as_stated' (h : Optimal S 𝒜) :
    ∀ A ∈ S.SATQ, ∀ B ∈ S.SATcap, (A ∩ B).Nonempty := fun A hA B hB =>
  Set.inter_comm A B ▸ lemma2_as_stated h B hB A hA

/-- If `SAT_∩` contains two disjoint sets then **no** CL algorithm is optimal. -/
theorem not_optimal_of_disjoint {A B : Set Θ} (hA : A ∈ S.SATcap) (hB : B ∈ S.SATcap)
    (hAB : Disjoint A B) (𝒜 : CLAlg Θ I P) : ¬ Optimal S 𝒜 := fun h => by
  obtain ⟨θ, hθ⟩ := h.nonempty_of_mem_SATcap (inter_mem_SATcap hA hB)
  exact Set.disjoint_left.1 hAB hθ.1 hθ.2

/-- **Supp. Proposition 2.** An optimal CL algorithm solves the optimal Idealized CL optimisation
problem: on `SAT_1 = B_1, …, SAT_{T-1} = B_{T-1}, SAT_T = A` it outputs `θ_T ∈ A ∩ B`.
(Correct, and immediate from Definition 5(i).) -/
theorem prop2 (h : Optimal S 𝒜) {ps : List P} {p : P} (hps : S.InQ ps) (hp : p ∈ S.Q) :
    (𝒜.run (ps ++ [p])).1 ∈ S.SAT p ∩ S.SATseq ps := by
  have := h.1 (ps ++ [p]) (InQ_append.2 ⟨hps, InQ_singleton.2 hp⟩)
  rw [SATseq_concat] at this
  exact ⟨this.2, this.1⟩

/-- **Supp. Proposition 2 (idealized form).** -/
theorem prop2_idealized {𝒜 : CLAlg Θ I (Set Θ)} (h : OptimalIdealized S 𝒜) {Bs : List (Set Θ)}
    {A : Set Θ} (hBs : ∀ B ∈ Bs, B ∈ S.SATQ) (hA : A ∈ S.SATQ) :
    (𝒜.run (Bs ++ [A])).1 ∈ A ∩ interL Bs := by
  have := h (Bs ++ [A]) (by
    intro B hB
    rcases List.mem_append.1 hB with hB | hB
    · exact hBs B hB
    · rw [List.mem_singleton.1 hB]; exact hA)
  rw [interL_append] at this
  exact ⟨this.2 A (by simp), this.1⟩

end literal

/-- **Supp. Proposition 1, as stated.** The proof assumes a solver `f : SAT_𝒬 × SAT_∩ → Θ` with
`f(A, B) ∈ A ∩ B` for *every* instance. Such an `f` exists only if every instance is non-empty, in
which case the indicator `1(A, B)` built in the proof is identically `1`. -/
theorem prop1_as_stated (S : Setting Θ P) (f : Set Θ → Set Θ → Θ)
    (hf : ∀ A ∈ S.SATQ, ∀ B ∈ S.SATcap, f A B ∈ A ∩ B) :
    ∀ A ∈ S.SATQ, ∀ B ∈ S.SATcap, (A ∩ B).Nonempty :=
  fun A hA B hB => ⟨_, hf A hA B hB⟩

/-- **Supp. Proposition 1, repaired.** If `f` returns a point of `A ∩ B` whenever `A ∩ B ≠ ∅`
(and anything otherwise), then `A ∩ B ≠ ∅ ↔ f(A, B) ∈ A ∩ B`: deciding reduces to searching
*plus one membership test*. -/
theorem prop1_repaired (f : Set Θ → Set Θ → Θ)
    (hf : ∀ A B : Set Θ, (A ∩ B).Nonempty → f A B ∈ A ∩ B) (A B : Set Θ) :
    (A ∩ B).Nonempty ↔ f A B ∈ A ∩ B :=
  ⟨hf A B, fun h => ⟨_, h⟩⟩

/-- **Lemma 2, repaired.** For a *weakly* optimal algorithm, `SAT_{1:t} ∩ SAT(P̂) ≠ ∅` iff the next
output lies in `SAT_{1:t} ∩ SAT(P̂)`. Note that checking the right-hand side requires evaluating
`𝒞(θ, P̂_i)` on all previous tasks, i.e. access to the past. -/
theorem lemma2_repaired {S : Setting Θ P} {𝒜 : CLAlg Θ I P} (h : WeaklyOptimal S 𝒜)
    {ps : List P} {p : P} (hps : S.InQ ps) (hp : p ∈ S.Q) :
    (S.SATseq ps ∩ S.SAT p).Nonempty ↔ (𝒜.run (ps ++ [p])).1 ∈ S.SATseq ps ∩ S.SAT p := by
  rw [← SATseq_concat]
  exact ⟨h.1 _ (InQ_append.2 ⟨hps, InQ_singleton.2 hp⟩), fun h' => ⟨_, h'⟩⟩

/-! ### Existence of optimal algorithms ⇔ finite intersection property -/

open Classical in
/-- The "perfect memory" algorithm: remember the list of all past solution sets and output a
point of their intersection (if there is one). -/
noncomputable def historyAlg (S : Setting Θ P) (θ₀ : Θ) : CLAlg Θ (List (Set Θ)) P where
  Aθ θ hist p := if h : (interL hist ∩ S.SAT p).Nonempty then h.some else θ
  AI _ hist p := hist ++ [S.SAT p]
  θ₀ := θ₀
  I₀ := []

theorem historyAlg_run_snd (S : Setting Θ P) (θ₀ : Θ) (ps : List P) :
    ((historyAlg S θ₀).run ps).2 = ps.map S.SAT := by
  induction ps using List.reverseRecOn with
  | nil => rfl
  | append_singleton ps p ih =>
    rw [run_concat, step_snd, ih, List.map_append, List.map_singleton]; rfl

open Classical in
theorem historyAlg_optimal_of_fip {S : Setting Θ P} (hS : S.FIP) (θ₀ : Θ) :
    Optimal S (historyAlg S θ₀) := by
  refine ⟨fun ps hps => ?_, fun θ' I' p q _ _ hpq => ?_⟩
  · induction ps using List.reverseRecOn with
    | nil => simp
    | append_singleton ps p _ =>
      have hne := hS _ hps
      rw [SATseq_concat, SATseq_eq_interL] at hne
      rw [run_concat, step_fst, historyAlg_run_snd]
      simp only [historyAlg, hne, ↓reduceDIte]
      rw [SATseq_concat, SATseq_eq_interL]
      exact hne.some_mem
  · classical
    have key : ∀ A B : Set Θ, A = B →
        (if h : (interL I' ∩ A).Nonempty then h.some else θ') =
          (if h : (interL I' ∩ B).Nonempty then h.some else θ') := by
      rintro A B rfl; rfl
    exact ⟨key _ _ hpq, by simp [historyAlg, hpq]⟩

/-- **Characterisation (new).** An optimal CL algorithm in the sense of Definition 5 exists if and
only if `SAT_𝒬` has the finite intersection property. -/
theorem exists_optimal_iff_fip (S : Setting Θ P) :
    (∃ 𝒜 : CLAlg Θ (List (Set Θ)) P, Optimal S 𝒜) ↔ S.FIP := by
  refine ⟨fun ⟨_, h⟩ => h.fip, fun hS => ?_⟩
  obtain ⟨θ₀, -⟩ := hS [] (by simp)
  exact ⟨_, historyAlg_optimal_of_fip hS θ₀⟩

/-! ### Supp. Lemma 1 (A.3) -/

/-- **Supp. Lemma 1, "if" direction fails as stated.** Solving the `T` optimisation instances
(Definition 5(i)) does not make an algorithm optimal, because Definition 5 also contains
condition (ii). (The "only if" direction is `prop2`.) -/
theorem suppLemma1_if_fails :
    ∃ (S : Setting Bool Bool) (𝒜 : CLAlg Bool Unit Bool),
      (∀ ps, S.InQ ps → (𝒜.run ps).1 ∈ S.SATseq ps) ∧ ¬ Optimal S 𝒜 := by
  refine ⟨⟨fun _ _ => True, Set.univ⟩, ⟨fun _ _ p => p, fun _ _ _ => (), false, ()⟩,
    fun ps _ => by simp, fun h => ?_⟩
  have := (h.2 false () true false trivial trivial rfl).1
  simp at this

end OptimalCL
