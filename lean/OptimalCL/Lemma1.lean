/-
# Lemma 1: optimal CL ⇔ optimal Idealized CL

**Lemma 1 (paper).** *Any optimal CL algorithm is an optimal Idealized CL algorithm relative to the
same criterion.* The paper's proof sets `𝒜_θ(θ_t, I_t, SAT(P̂_t)) = Â_θ(θ_t, I_t, P̂_t)`; condition (ii)
of Definition 5 makes this well defined. The paper adds "the reverse is immediate, too".

**Verdict: correct (both directions).** The forward direction needs the axiom of choice to pick,
for every `A ∈ SAT_𝒬`, some `P̂ ∈ 𝒬` with `SAT(P̂) = A`. Note that this choice is in general not
computable, which matters when Lemma 1 is later used to transfer *computational* statements
(Lemma 2, Proposition 2 of the supplement): the logical equivalence proved here says nothing about
the cost of computing `SAT(P̂)` or a pre-image of `A`.
-/
import OptimalCL.Basic

namespace OptimalCL

universe u v w

variable {Θ : Type u} {P : Type v} {I : Type w}

namespace CLAlg

open Classical in
/-- The Idealized CL algorithm induced by a CL algorithm (proof of Lemma 1): on input
`A ∈ SAT_𝒬`, choose `P̂ ∈ 𝒬` with `SAT(P̂) = A` and run `Â` on it. Inputs outside `SAT_𝒬` are
never used; on them the state is left unchanged. -/
noncomputable def idealize (S : Setting Θ P) (𝒜 : CLAlg Θ I P) : CLAlg Θ I (Set Θ) where
  Aθ θ i A := if h : A ∈ S.SATQ then 𝒜.Aθ θ i (Classical.choose h) else θ
  AI θ i A := if h : A ∈ S.SATQ then 𝒜.AI θ i (Classical.choose h) else i
  θ₀ := 𝒜.θ₀
  I₀ := 𝒜.I₀

/-- The CL algorithm induced by an Idealized CL algorithm ("the reverse is immediate"):
`Â_θ(θ, I, P̂) = 𝒜_θ(θ, I, SAT(P̂))`. -/
def deidealize (S : Setting Θ P) (𝒜 : CLAlg Θ I (Set Θ)) : CLAlg Θ I P where
  Aθ θ i p := 𝒜.Aθ θ i (S.SAT p)
  AI θ i p := 𝒜.AI θ i (S.SAT p)
  θ₀ := 𝒜.θ₀
  I₀ := 𝒜.I₀

end CLAlg

open CLAlg Setting

section
variable {S : Setting Θ P} {𝒜 : CLAlg Θ I P}

/-- Condition (ii) of Definition 5 (shared by `Optimal` and `WeaklyOptimal`). -/
def CondII (S : Setting Θ P) (𝒜 : CLAlg Θ I P) : Prop :=
  ∀ (θ' : Θ) (I' : I) (p q : P), p ∈ S.Q → q ∈ S.Q → S.SAT p = S.SAT q →
      𝒜.Aθ θ' I' p = 𝒜.Aθ θ' I' q ∧ 𝒜.AI θ' I' p = 𝒜.AI θ' I' q

theorem Optimal.condII (h : Optimal S 𝒜) : CondII S 𝒜 := h.2
theorem WeaklyOptimal.condII (h : WeaklyOptimal S 𝒜) : CondII S 𝒜 := h.2

/-- With condition (ii), the idealized algorithm agrees with the original one on `SAT(P̂)`. -/
theorem idealize_Aθ_SAT (h2 : CondII S 𝒜) (θ : Θ) (i : I) {p : P} (hp : p ∈ S.Q) :
    (𝒜.idealize S).Aθ θ i (S.SAT p) = 𝒜.Aθ θ i p := by
  have hmem : S.SAT p ∈ S.SATQ := SAT_mem_SATQ hp
  have hspec := Classical.choose_spec hmem
  simp only [idealize, hmem, ↓reduceDIte]
  exact (h2 θ i _ p hspec.1 hp hspec.2).1

theorem idealize_AI_SAT (h2 : CondII S 𝒜) (θ : Θ) (i : I) {p : P} (hp : p ∈ S.Q) :
    (𝒜.idealize S).AI θ i (S.SAT p) = 𝒜.AI θ i p := by
  have hmem : S.SAT p ∈ S.SATQ := SAT_mem_SATQ hp
  have hspec := Classical.choose_spec hmem
  simp only [idealize, hmem, ↓reduceDIte]
  exact (h2 θ i _ p hspec.1 hp hspec.2).2

theorem idealize_step (h2 : CondII S 𝒜) (s : Θ × I) {p : P} (hp : p ∈ S.Q) :
    (𝒜.idealize S).step s (S.SAT p) = 𝒜.step s p := by
  simp only [CLAlg.step, idealize_Aθ_SAT h2 _ _ hp, idealize_AI_SAT h2 _ _ hp]

theorem idealize_runFrom (h2 : CondII S 𝒜) :
    ∀ (s : Θ × I) (ps : List P), S.InQ ps →
      (𝒜.idealize S).runFrom s (ps.map S.SAT) = 𝒜.runFrom s ps
  | _, [], _ => rfl
  | s, p :: ps, hps => by
    have hp : p ∈ S.Q := hps p (by simp)
    have hps' : S.InQ ps := fun q hq => hps q (by simp [hq])
    simp only [List.map_cons, runFrom_cons, idealize_step h2 s hp]
    exact idealize_runFrom h2 _ ps hps'

/-- Running the idealized algorithm on `SAT_1, …, SAT_t` reproduces `(θ_t, I_t)`. -/
theorem idealize_run (h2 : CondII S 𝒜) {ps : List P} (hps : S.InQ ps) :
    (𝒜.idealize S).run (ps.map S.SAT) = 𝒜.run ps :=
  idealize_runFrom h2 _ ps hps

/-- **Lemma 1.** Any optimal CL algorithm is an optimal Idealized CL algorithm relative to the same
criterion; explicitly, `𝒜.idealize S` is optimal and agrees with `𝒜` on `SAT(P̂)` for `P̂ ∈ 𝒬`. -/
theorem lemma1 (h : Optimal S 𝒜) :
    OptimalIdealized S (𝒜.idealize S) ∧
      ∀ (θ : Θ) (i : I) (p : P), p ∈ S.Q →
        (𝒜.idealize S).Aθ θ i (S.SAT p) = 𝒜.Aθ θ i p ∧
        (𝒜.idealize S).AI θ i (S.SAT p) = 𝒜.AI θ i p := by
  refine ⟨?_, fun θ i p hp => ?_⟩
  · intro As hAs
    obtain ⟨ps, hps, rfl⟩ := exists_tasks_of_sets As hAs
    rw [idealize_run h.condII hps, ← SATseq_eq_interL]
    exact h.1 ps hps
  · exact ⟨idealize_Aθ_SAT h.condII θ i hp, idealize_AI_SAT h.condII θ i hp⟩

/-- The same construction transports *weak* optimality (used for the repaired statements). -/
theorem lemma1_weak (h : WeaklyOptimal S 𝒜) :
    ∀ As : List (Set Θ), (∀ A ∈ As, A ∈ S.SATQ) → (interL As).Nonempty →
      ((𝒜.idealize S).run As).1 ∈ interL As := by
  intro As hAs hne
  obtain ⟨ps, hps, rfl⟩ := exists_tasks_of_sets As hAs
  rw [idealize_run h.condII hps, ← SATseq_eq_interL] at *
  exact h.1 ps hps hne

end

theorem deidealize_run (S : Setting Θ P) (𝒜 : CLAlg Θ I (Set Θ)) (ps : List P) :
    (𝒜.deidealize S).run ps = 𝒜.run (ps.map S.SAT) := by
  suffices ∀ s, (𝒜.deidealize S).runFrom s ps = 𝒜.runFrom s (ps.map S.SAT) from this _
  induction ps with
  | nil => intro s; rfl
  | cons p ps ih => intro s; exact ih _

/-- **Lemma 1, converse** ("the reverse is immediate, too"): an optimal Idealized CL algorithm
yields an optimal CL algorithm. -/
theorem lemma1_converse (S : Setting Θ P) (𝒜 : CLAlg Θ I (Set Θ)) (h : OptimalIdealized S 𝒜) :
    Optimal S (𝒜.deidealize S) := by
  refine ⟨fun ps hps => ?_, fun θ' I' p q _ _ hpq => ?_⟩
  · rw [deidealize_run, SATseq_eq_interL]
    refine h _ fun A hA => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hA
    exact SAT_mem_SATQ (hps p hp)
  · simp [CLAlg.deidealize, hpq]

/-- **Lemma 1 as an equivalence**: an optimal CL algorithm exists iff an optimal Idealized CL
algorithm (with the same information space) exists. -/
theorem lemma1_iff (S : Setting Θ P) :
    (∃ 𝒜 : CLAlg Θ I P, Optimal S 𝒜) ↔ ∃ 𝒜 : CLAlg Θ I (Set Θ), OptimalIdealized S 𝒜 :=
  ⟨fun ⟨_, h⟩ => ⟨_, (lemma1 h).1⟩, fun ⟨𝒜, h⟩ => ⟨_, lemma1_converse S 𝒜 h⟩⟩

end OptimalCL
