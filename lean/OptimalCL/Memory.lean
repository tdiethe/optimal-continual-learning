/-
# Section 5.2 / Supplement B: perfect memory

Paper statements checked here:

* **Definitions 9–11** – minimal cover, minimal representation, perfect memory.
* **Lemma 4 = Supp. Proposition 7** – existence of a "Decision Problem Oracle set" `C_t = h(θ_t, I_t)`.
* **Theorem 2 = Supp. Proposition 8** – under Assumptions 1–3, optimal CL has perfect memory.
* **Corollary 2 = Supp. Proposition 9** – under Assumption 4, optimal CL has perfect memory.

## Findings

* **Lemma 4** is true for the literal Definition 5, but only trivially: `h ≡ Θ` works, because by
  the finite intersection property every `SAT_{1:t} ∩ A` is non-empty (`lemma4_as_stated`). In
  particular Lemma 4 yields no memory lower bound. (Under *weak* optimality Lemma 4 is false; see
  `OptimalCL.Intervals`.)
* **Theorem 2 and Corollary 2 are false.** `rays`/`jumpAlg` below is an optimal CL algorithm
  (Definition 5) on `Θ = ℕ` with tasks `SAT(n) = [n, ∞)`, satisfying Assumptions 1, 2, 3 and 4 and
  admitting minimal representations, but which does **not** have perfect memory, under either
  reading of the quantifier over minimal representations in Definition 11
  (`theorem2_counterexample`, `corollary2_counterexample`). The gap is in the "necessity" part of
  Supp. Proposition 8, which shows that the sets `C̃_t \ {θ}` fail to be oracle sets with respect to the
  *intersection* `⋂_{i>t} A_i = E(θ)` – which is not a member of `SAT_𝒬` – and then concludes
  `C_t ⊇ F ∩ SAT_{1:t}` without an argument; and in Supp. Proposition 9, where `C_t ∩ E(θ) ≠ ∅` is
  turned into `θ ∈ C_t`, which only follows if `E(θ) = {θ}`.
* **What is true** (`same_state_common_point`, `run_ne_of_separating`): if two histories `H, H'`
  lead a (weakly) optimal algorithm to the same internal state, then every continuation that is
  feasible after both must be feasible after both *simultaneously*. Hence the state must
  distinguish histories whenever some future task meets `SAT(H)` and `SAT(H')` but not their
  intersection; `run_injOn_separated` / `card_le_of_separated` turn this into a lower bound on the
  size of the state space. This is a correct, if weaker, "memory" statement; note that it never
  forces the state to distinguish *nested* histories (`SAT(H') ⊆ SAT(H)`).
-/
import OptimalCL.Equivalence

namespace OptimalCL

universe u v w

variable {Θ : Type u} {P : Type v} {I : Type w}

open Setting CLAlg

namespace Setting

variable (S : Setting Θ P)

/-- **Definition 9 (Minimal cover).** `{E(θ_i)}_{i ∈ ι}` covers `⋃_{A ∈ SAT_𝒬} A` and is pairwise
disjoint. (We read "cover" as `⋃_i E(θ_i) = ⋃ SAT_𝒬`, matching Remark 11's "partition".) -/
structure MinimalCover (ι : Type u) where
  /-- the points `θ_i` -/
  pt : ι → Θ
  cover : ⋃ i, S.E (pt i) = ⋃₀ S.SATQ
  disj : Pairwise fun i j => Disjoint (S.E (pt i)) (S.E (pt j))

/-- **Definition 10 (Minimal representation).** `F = {f(i)}_{i ∈ ι}` with `f(i) ∈ E(θ_i)` for a
minimal cover `{E(θ_i)}_{i ∈ ι}`. -/
def IsMinimalRepresentation (F : Set Θ) : Prop :=
  ∃ (ι : Type u) (c : S.MinimalCover ι) (f : ι → Θ), (∀ i, f i ∈ S.E (c.pt i)) ∧ F = Set.range f

/-- **Supp. Assumption 3 (Finite identifiability)**, in the form of Theorem 2: for every `θ` there
are finitely many `A_t ∈ SAT_𝒬` with `⋂_t A_t = E(θ)`. -/
def Assumption3 : Prop :=
  ∀ θ : Θ, ∃ As : List (Set Θ), As ≠ [] ∧ (∀ A ∈ As, A ∈ S.SATQ) ∧ interL As = S.E θ

/-- **Supp. Assumption 4 (Identifiability)**, hypothesis of Corollary 2: `E(θ) ∈ SAT_𝒬` for all `θ`. -/
def Assumption4 : Prop := ∀ θ : Θ, S.E θ ∈ S.SATQ

theorem Assumption4.assumption3 {S : Setting Θ P} (h : S.Assumption4) : S.Assumption3 :=
  fun θ => ⟨[S.E θ], by simp, by simpa using h θ, by ext; simp⟩

end Setting

/-- **Definition 11 (Perfect memory)** relative to a fixed set `F`: there is `h : Θ × ℐ → 2^Θ` with
`SAT_{1:t} ⊇ h(θ_t, I_t) ⊇ F ∩ SAT_{1:t}` for every (non-empty) task sequence in `𝒬`. -/
def PerfectMemoryWith (S : Setting Θ P) (𝒜 : CLAlg Θ I P) (F : Set Θ) : Prop :=
  ∃ h : Θ → I → Set Θ, ∀ ps : List P, ps ≠ [] → S.InQ ps →
    h (𝒜.run ps).1 (𝒜.run ps).2 ⊆ S.SATseq ps ∧ F ∩ S.SATseq ps ⊆ h (𝒜.run ps).1 (𝒜.run ps).2

/-- **Definition 11**, reading "for some fixed but arbitrary minimal representation" as *for
every* minimal representation. -/
def HasPerfectMemory (S : Setting Θ P) (𝒜 : CLAlg Θ I P) : Prop :=
  ∀ F, S.IsMinimalRepresentation F → PerfectMemoryWith S 𝒜 F

/-- **Definition 11**, reading the quantifier as *for some* minimal representation. -/
def HasPerfectMemory' (S : Setting Θ P) (𝒜 : CLAlg Θ I P) : Prop :=
  ∃ F, S.IsMinimalRepresentation F ∧ PerfectMemoryWith S 𝒜 F

/-- **Supp. Definition 2 (Decision Problem Oracle set)** along the runs of `𝒜`:
`h(θ_t, I_t) ∩ A = ∅ ⇔ SAT_{1:t} ∩ A = ∅` for all `A ∈ SAT_𝒬`. -/
def IsDecisionOracle (S : Setting Θ P) (𝒜 : CLAlg Θ I P) (h : Θ → I → Set Θ) : Prop :=
  ∀ ps : List P, S.InQ ps → ∀ A ∈ S.SATQ,
    (h (𝒜.run ps).1 (𝒜.run ps).2 ∩ A = ∅ ↔ S.SATseq ps ∩ A = ∅)

/-- The hypotheses of **Theorem 2** on `C_t = h(θ_t, I_t)`: the oracle property of Lemma 4,
Assumption 1 (`C_t ⊆ SAT_{1:t}`) and Assumption 2 (`C_t ⊆ C_{t-1}`). -/
def Thm2Hyp (S : Setting Θ P) (𝒜 : CLAlg Θ I P) (h : Θ → I → Set Θ) : Prop :=
  IsDecisionOracle S 𝒜 h ∧
  (∀ ps : List P, S.InQ ps → h (𝒜.run ps).1 (𝒜.run ps).2 ⊆ S.SATseq ps) ∧
  (∀ (ps : List P) (p : P), S.InQ (ps ++ [p]) →
    h (𝒜.run (ps ++ [p])).1 (𝒜.run (ps ++ [p])).2 ⊆ h (𝒜.run ps).1 (𝒜.run ps).2)

/-- **Lemma 4 / Supp. Proposition 7, as stated: true but trivial.** For an optimal algorithm the
constant decoder `h ≡ Θ` is a Decision Problem Oracle set at every step. -/
theorem lemma4_as_stated {S : Setting Θ P} {𝒜 : CLAlg Θ I P} (hopt : Optimal S 𝒜) :
    IsDecisionOracle S 𝒜 (fun _ _ => Set.univ) := by
  rintro ps hps _ ⟨p, hp, rfl⟩
  have h1 : (S.SAT p).Nonempty := by
    simpa using hopt.fip [p] (InQ_singleton.2 hp)
  have h2 : (S.SATseq ps ∩ S.SAT p).Nonempty := by
    rw [← SATseq_concat]; exact hopt.fip _ (InQ_append.2 ⟨hps, InQ_singleton.2 hp⟩)
  simp only [Set.univ_inter]
  exact ⟨fun h => absurd h h1.ne_empty, fun h => absurd h h2.ne_empty⟩

/-! ### A correct memory statement -/

section separation

variable {S : Setting Θ P} {𝒜 : CLAlg Θ I P}

/-- **State-separation theorem (new, correct).** If histories `H` and `H'` lead a weakly optimal
algorithm to the same state, then for every continuation `G` that is feasible after `H` and after
`H'`, the three solution sets have a common point (the common output after `G`). -/
theorem same_state_common_point (hw : WeaklyOptimal S 𝒜) {H H' G : List P} (hH : S.InQ H)
    (hH' : S.InQ H') (hG : S.InQ G) (hs : 𝒜.run H = 𝒜.run H')
    (h₁ : (S.SATseq (H ++ G)).Nonempty) (h₂ : (S.SATseq (H' ++ G)).Nonempty) :
    (S.SATseq H ∩ S.SATseq H' ∩ S.SATseq G).Nonempty := by
  have e : 𝒜.run (H ++ G) = 𝒜.run (H' ++ G) := by rw [run_append, run_append, hs]
  have m₁ := hw.1 _ (InQ_append.2 ⟨hH, hG⟩) h₁
  have m₂ := hw.1 _ (InQ_append.2 ⟨hH', hG⟩) h₂
  rw [e, SATseq_append] at m₁
  rw [SATseq_append] at m₂
  exact ⟨_, ⟨m₁.1, m₂.1⟩, m₂.2⟩

/-- **Corollary.** If a single future task `A = SAT(p)` meets `SAT(H)` and `SAT(H')` but not their
intersection, a weakly optimal algorithm must be in different states after `H` and after `H'`. -/
theorem run_ne_of_separating (hw : WeaklyOptimal S 𝒜) {H H' : List P} {p : P} (hH : S.InQ H)
    (hH' : S.InQ H') (hp : p ∈ S.Q) (h₁ : (S.SATseq H ∩ S.SAT p).Nonempty)
    (h₂ : (S.SATseq H' ∩ S.SAT p).Nonempty) (h₃ : S.SATseq H ∩ S.SATseq H' ∩ S.SAT p = ∅) :
    𝒜.run H ≠ 𝒜.run H' := by
  intro hs
  have := same_state_common_point hw hH hH' (InQ_singleton.2 hp) hs
    (by rwa [SATseq_concat]) (by rwa [SATseq_concat])
  rw [SATseq_singleton, h₃] at this
  exact Set.not_nonempty_empty this

/-- Two histories are *separated* by a task `p ∈ 𝒬` if `SAT(p)` meets both `SAT(H)` and `SAT(H')`
but not `SAT(H) ∩ SAT(H')`. (Nested histories, `SAT(H') ⊆ SAT(H)`, are never separated.) -/
def Separated (S : Setting Θ P) (H H' : List P) : Prop :=
  ∃ p ∈ S.Q, (S.SATseq H ∩ S.SAT p).Nonempty ∧ (S.SATseq H' ∩ S.SAT p).Nonempty ∧
    S.SATseq H ∩ S.SATseq H' ∩ S.SAT p = ∅

/-- **Memory lower bound (new, correct).** A weakly optimal algorithm's state map `H ↦ (θ_t, I_t)`
is injective on every family of histories that are pairwise separated; hence its state space
`Θ × ℐ` is at least as large as any such family. -/
theorem run_injOn_separated (hw : WeaklyOptimal S 𝒜) {𝓗 : Set (List P)}
    (hQ : ∀ H ∈ 𝓗, S.InQ H) (hsep : 𝓗.Pairwise (Separated S)) : Set.InjOn 𝒜.run 𝓗 := by
  intro H hH H' hH' hs
  by_contra hne
  obtain ⟨p, hp, h₁, h₂, h₃⟩ := hsep hH hH' hne
  exact run_ne_of_separating hw (hQ H hH) (hQ H' hH') hp h₁ h₂ h₃ hs

theorem card_le_of_separated (hw : WeaklyOptimal S 𝒜) {𝓗 : Set (List P)}
    (hQ : ∀ H ∈ 𝓗, S.InQ H) (hsep : 𝓗.Pairwise (Separated S)) :
    Cardinal.lift.{max u w} (Cardinal.mk 𝓗) ≤ Cardinal.lift.{v} (Cardinal.mk (Θ × I)) :=
  Cardinal.lift_mk_le_lift_mk_of_injective (f := fun H : 𝓗 => 𝒜.run H.1)
    fun a b h => Subtype.ext (run_injOn_separated hw hQ hsep a.2 b.2 h)

end separation

/-! ### Counterexample to Theorem 2 and Corollary 2 -/

/-- `Θ = ℕ`, tasks `n ∈ ℕ` with `SAT(n) = [n, ∞)`, `𝒬 = ℕ`. -/
def rays : Setting ℕ ℕ where
  C θ n := n ≤ θ
  Q := Set.univ

/-- An optimal CL algorithm on `rays` with no information state: keep `θ` if it is still feasible,
otherwise jump to `2n + 2`. It forgets whether the largest constraint seen so far was `n` or
anything in `(n, 2n + 2)`. -/
def jumpAlg : CLAlg ℕ Unit ℕ where
  Aθ θ _ n := if n < θ then θ else 2 * n + 2
  AI _ _ _ := ()
  θ₀ := 0
  I₀ := ()

theorem rays_SAT (n : ℕ) : rays.SAT n = Set.Ici n := by ext; simp [rays, SAT]

theorem rays_SATQ {A : Set ℕ} : A ∈ rays.SATQ ↔ ∃ n, A = Set.Ici n := by
  constructor
  · rintro ⟨n, -, rfl⟩; exact ⟨n, rays_SAT n⟩
  · rintro ⟨n, rfl⟩; exact ⟨n, trivial, rays_SAT n⟩

theorem rays_InQ (ps : List ℕ) : rays.InQ ps := fun _ _ => trivial

theorem jumpAlg_step_ge (s : ℕ × Unit) (n : ℕ) : s.1 ≤ (jumpAlg.step s n).1 := by
  simp only [step_fst, jumpAlg]; split_ifs <;> omega

theorem jumpAlg_step_gt (s : ℕ × Unit) (n : ℕ) : n < (jumpAlg.step s n).1 := by
  simp only [step_fst, jumpAlg]; split_ifs <;> omega

/-- Invariant: `θ_t` is strictly larger than every task seen so far. -/
theorem jumpAlg_lt (ps : List ℕ) : ∀ p ∈ ps, p < (jumpAlg.run ps).1 := by
  induction ps using List.reverseRecOn with
  | nil => simp
  | append_singleton ps n ih =>
    intro p hp
    rw [run_concat]
    rcases List.mem_append.1 hp with hp | hp
    · exact (ih p hp).trans_le (jumpAlg_step_ge _ _)
    · rw [List.mem_singleton.1 hp]; exact jumpAlg_step_gt _ _

/-- `jumpAlg` is optimal in the sense of Definition 5 (both conditions). -/
theorem jumpAlg_optimal : Optimal rays jumpAlg := by
  refine ⟨fun ps _ p hp => (jumpAlg_lt ps p hp).le, fun θ' I' p q _ _ hpq => ?_⟩
  rw [rays_SAT, rays_SAT] at hpq
  rw [Set.Ici_inj.1 hpq]; exact ⟨rfl, rfl⟩

theorem rays_E (θ : ℕ) : rays.E θ = Set.Ici θ := by
  apply (E_subset_of_mem (rays_SATQ.2 ⟨θ, rfl⟩) (Set.mem_Ici.2 le_rfl)).antisymm
  intro x hx
  refine mem_E.2 fun A hA hθ => ?_
  obtain ⟨n, rfl⟩ := rays_SATQ.1 hA
  exact Set.mem_Ici.2 (le_trans (Set.mem_Ici.1 hθ) (Set.mem_Ici.1 hx))

/-- Assumption 4 (hence Assumption 3) holds for `rays`. -/
theorem rays_assumption4 : rays.Assumption4 := fun θ => rays_SATQ.2 ⟨θ, rays_E θ⟩

theorem rays_assumption3 : rays.Assumption3 := rays_assumption4.assumption3

theorem rays_union : ⋃₀ rays.SATQ = Set.univ :=
  Set.eq_univ_of_forall fun x => ⟨Set.Ici 0, rays_SATQ.2 ⟨0, rfl⟩, Nat.zero_le x⟩

/-- `{0}` is a minimal representation for `rays` (so the "for all" reading is not vacuous). -/
theorem rays_minimalRepresentation : rays.IsMinimalRepresentation {0} := by
  refine ⟨PUnit, ⟨fun _ => 0, ?_, fun i j hij => absurd (Subsingleton.elim i j) hij⟩,
    fun _ => 0, fun _ => by simp [rays_E], by ext; simp⟩
  rw [rays_union, rays_E]
  ext x; simp

/-- Every minimal representation for `rays` is non-empty. -/
theorem rays_minimalRepresentation_nonempty {F : Set ℕ} (hF : rays.IsMinimalRepresentation F) :
    F.Nonempty := by
  obtain ⟨ι, c, f, -, rfl⟩ := hF
  have h0 : (0 : ℕ) ∈ ⋃ i, rays.E (c.pt i) := by rw [c.cover, rays_union]; trivial
  obtain ⟨i, -⟩ := Set.mem_iUnion.1 h0
  exact ⟨f i, i, rfl⟩

/-- The decoder `h(θ, ·) = [θ, ∞)` satisfies every hypothesis of Theorem 2 for `jumpAlg`. -/
theorem jumpAlg_thm2Hyp : Thm2Hyp rays jumpAlg (fun θ _ => Set.Ici θ) := by
  refine ⟨?_, fun ps _ x hx p hp => ((jumpAlg_lt ps p hp).le.trans hx), fun ps p _ => ?_⟩
  · rintro ps - A hA
    obtain ⟨n, rfl⟩ := rays_SATQ.1 hA
    have h₁ : (Set.Ici (jumpAlg.run ps).1 ∩ Set.Ici n).Nonempty :=
      ⟨max (jumpAlg.run ps).1 n, Set.mem_Ici.2 (le_max_left _ _), Set.mem_Ici.2 (le_max_right _ _)⟩
    have h₂ : (rays.SATseq ps ∩ Set.Ici n).Nonempty := by
      rw [← rays_SAT, ← SATseq_concat]; exact jumpAlg_optimal.fip _ (rays_InQ _)
    exact ⟨fun h => absurd h h₁.ne_empty, fun h => absurd h h₂.ne_empty⟩
  · rw [run_concat]; exact Set.Ici_subset_Ici.2 (jumpAlg_step_ge _ _)

theorem jumpAlg_run_aa (a : ℕ) : jumpAlg.run [a, a] = (2 * a + 2, ()) := by
  simp only [CLAlg.run, CLAlg.runFrom, List.foldl, CLAlg.step, jumpAlg]
  split_ifs <;> first | omega | rfl

theorem jumpAlg_run_two (a : ℕ) : jumpAlg.run [a, a + 1] = (2 * a + 2, ()) := by
  simp only [CLAlg.run, CLAlg.runFrom, List.foldl, CLAlg.step, jumpAlg]
  split_ifs <;> first | omega | rfl

/-- **Key lemma.** For *any* non-empty `F ⊆ ℕ`, `jumpAlg` does not satisfy Definition 11 relative
to `F`: for `a ∈ F`, the histories `[a, a]` and `[a, a+1]` lead to the same state `(2a+2, ())`,
but `a ∈ F ∩ SAT_{1:2}` for the first and `a ∉ SAT_{1:2}` for the second. Both histories have
length 2, so the argument also rules out decoders `h_t` that may depend on `t`. -/
theorem jumpAlg_not_perfectMemoryWith {F : Set ℕ} (hF : F.Nonempty) :
    ¬ PerfectMemoryWith rays jumpAlg F := by
  rintro ⟨h, hh⟩
  obtain ⟨a, ha⟩ := hF
  have h1 := (hh [a, a] (by simp) (rays_InQ _)).2
  have h2 := (hh [a, a + 1] (by simp) (rays_InQ _)).1
  rw [jumpAlg_run_aa] at h1
  rw [jumpAlg_run_two] at h2
  have : a ∈ rays.SATseq [a, a + 1] := h2 (h1 ⟨ha, by simp [rays]⟩)
  simp [rays] at this

/-- `jumpAlg` has perfect memory in neither reading of Definition 11. -/
theorem jumpAlg_not_perfectMemory :
    ¬ HasPerfectMemory rays jumpAlg ∧ ¬ HasPerfectMemory' rays jumpAlg :=
  ⟨fun h => jumpAlg_not_perfectMemoryWith ⟨0, rfl⟩ (h _ rays_minimalRepresentation),
    fun ⟨_, hF, h⟩ => jumpAlg_not_perfectMemoryWith (rays_minimalRepresentation_nonempty hF) h⟩

/-- **Theorem 2 is false.** All its hypotheses hold for `rays`/`jumpAlg` — optimality
(Definition 5), a decoder `h` satisfying the oracle property of Lemma 4 and Assumptions 1 and 2,
and Assumption 3 — yet `jumpAlg` does not have perfect memory (in either reading). -/
theorem theorem2_counterexample :
    Optimal rays jumpAlg ∧ (∃ h, Thm2Hyp rays jumpAlg h) ∧ rays.Assumption3 ∧
      ¬ HasPerfectMemory rays jumpAlg ∧ ¬ HasPerfectMemory' rays jumpAlg :=
  ⟨jumpAlg_optimal, ⟨_, jumpAlg_thm2Hyp⟩, rays_assumption3, jumpAlg_not_perfectMemory⟩

/-- **Corollary 2 is false.** `rays` satisfies Assumption 4 (`E(θ) ∈ SAT_𝒬` for all `θ`) and
`jumpAlg` is optimal, yet `jumpAlg` does not have perfect memory (in either reading). -/
theorem corollary2_counterexample :
    Optimal rays jumpAlg ∧ rays.Assumption4 ∧
      ¬ HasPerfectMemory rays jumpAlg ∧ ¬ HasPerfectMemory' rays jumpAlg :=
  ⟨jumpAlg_optimal, rays_assumption4, jumpAlg_not_perfectMemory⟩

/-- **Example 2 / Corollary 2 is vacuous where the paper applies it.** Example 2 argues that
`E(θ) = {θ} ∈ SAT_𝒬` for all `θ`. With two distinct parameters this rules out every optimal CL
algorithm. -/
theorem singletons_no_optimal (S : Setting Θ P) (hS : ∀ θ, ({θ} : Set Θ) ∈ S.SATQ)
    {θ₁ θ₂ : Θ} (hne : θ₁ ≠ θ₂) (𝒜 : CLAlg Θ I P) : ¬ Optimal S 𝒜 :=
  not_optimal_of_disjoint (SATQ_subset_SATcap (hS θ₁)) (SATQ_subset_SATcap (hS θ₂))
    (Set.disjoint_singleton.2 hne) 𝒜

end OptimalCL
