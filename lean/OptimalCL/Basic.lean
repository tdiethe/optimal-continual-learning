/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).

# Basic definitions

Formalisation of Sections 2–4 of

  J. Knoblauch, H. Husain, T. Diethe,
  *Optimal Continual Learning has Perfect Memory and is NP-hard*, ICML 2020 (PMLR 119).

Paper numbering refers to the PMLR main text; `Supp.` refers to the PMLR supplement
(in the arXiv version the appendix is merged and the supplement's Definition 1/2,
Corollary 1 and Lemma 1 are renumbered Definition 12/13, Corollary 3 and Lemma 5).

## Modelling choices

* `Θ` is the parameter space and `P` is an abstract type standing for `𝒫(𝒳 × 𝒴)`, the
  space of task distributions. Nothing in the paper's proofs uses any structure of
  `𝒫(𝒳 × 𝒴)`, so we keep it abstract.
* The binary criterion `𝒞 : Θ × 𝒫(𝒳 × 𝒴) → {0,1}` is modelled as a predicate `C : Θ → P → Prop`.
* A finite sequence of tasks `{P̂_t}_{t=1}^T` is a `List P` (head = first task).
* A CL algorithm (Definition 3) and an Idealized CL algorithm (Definition 6) have exactly the same
  shape; they differ only in the type of the third argument (`P` vs. `Set Θ`). We therefore use
  one structure `CLAlg Θ I X` and instantiate `X := P` or `X := Set Θ`.
-/
import Mathlib

namespace OptimalCL

universe u v w

/-- A learning *setting*: a criterion `C` (Definition 4 / Remark 9) and the class `Q` of admissible
task distributions (Definition 5, Remark 7). -/
structure Setting (Θ : Type u) (P : Type v) where
  /-- The optimality criterion `𝒞(θ, P̂) = 1`. -/
  C : Θ → P → Prop
  /-- The admissible task distributions `𝒬 ⊆ 𝒫(𝒳 × 𝒴)`. -/
  Q : Set P

/-- Intersection of a finite list of sets (`⋂_{A ∈ As} A`, with `⋂ [] = univ`). -/
def interL {Θ : Type u} (As : List (Set Θ)) : Set Θ := {θ | ∀ A ∈ As, θ ∈ A}

@[simp] theorem mem_interL {Θ : Type u} {As : List (Set Θ)} {θ : Θ} :
    θ ∈ interL As ↔ ∀ A ∈ As, θ ∈ A := Iff.rfl

@[simp] theorem interL_nil {Θ : Type u} : interL ([] : List (Set Θ)) = Set.univ := by
  ext; simp

theorem interL_append {Θ : Type u} (As Bs : List (Set Θ)) :
    interL (As ++ Bs) = interL As ∩ interL Bs := by
  ext θ; simp only [mem_interL, List.mem_append, Set.mem_inter_iff]
  constructor
  · intro h; exact ⟨fun A hA => h A (Or.inl hA), fun A hA => h A (Or.inr hA)⟩
  · rintro ⟨h₁, h₂⟩ A (hA | hA)
    exacts [h₁ A hA, h₂ A hA]

namespace Setting

variable {Θ : Type u} {P : Type v} (S : Setting Θ P)

/-- **Definition 4.** `SAT(P̂) = {θ ∈ Θ : 𝒞(θ, P̂) = 1}`. -/
def SAT (p : P) : Set Θ := {θ | S.C θ p}

/-- **Definition 4.** `SAT_𝒬 = {SAT(P̂) : P̂ ∈ 𝒬}`. -/
def SATQ : Set (Set Θ) := S.SAT '' S.Q

/-- **Definition 4.** `SAT_∩ = {⋂_{i=1}^t A_i : A_i ∈ SAT_𝒬, 1 ≤ t}`: all finite, non-empty
intersections of members of `SAT_𝒬`. -/
def SATcap : Set (Set Θ) :=
  {B | ∃ As : List (Set Θ), As ≠ [] ∧ (∀ A ∈ As, A ∈ S.SATQ) ∧ B = interL As}

/-- A finite task sequence all of whose members lie in `𝒬`. -/
def InQ (ps : List P) : Prop := ∀ p ∈ ps, p ∈ S.Q

/-- **Definition 4.** `SAT_{1:t} = ⋂_{i=1}^t SAT(P̂_i)` for the task sequence `ps = [P̂_1, …, P̂_t]`. -/
def SATseq (ps : List P) : Set Θ := {θ | ∀ p ∈ ps, S.C θ p}

variable {S}

@[simp] theorem mem_SAT {p : P} {θ : Θ} : θ ∈ S.SAT p ↔ S.C θ p := Iff.rfl

@[simp] theorem mem_SATseq {ps : List P} {θ : Θ} : θ ∈ S.SATseq ps ↔ ∀ p ∈ ps, S.C θ p := Iff.rfl

@[simp] theorem SATseq_nil : S.SATseq [] = Set.univ := by ext; simp

theorem SATseq_append (ps qs : List P) : S.SATseq (ps ++ qs) = S.SATseq ps ∩ S.SATseq qs := by
  ext θ; simp only [mem_SATseq, List.mem_append, Set.mem_inter_iff]
  constructor
  · intro h; exact ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩
  · rintro ⟨h₁, h₂⟩ p (hp | hp)
    exacts [h₁ p hp, h₂ p hp]

@[simp] theorem SATseq_singleton (p : P) : S.SATseq [p] = S.SAT p := by ext; simp

theorem SATseq_concat (ps : List P) (p : P) : S.SATseq (ps ++ [p]) = S.SATseq ps ∩ S.SAT p := by
  rw [SATseq_append, SATseq_singleton]

theorem SATseq_eq_interL (ps : List P) : S.SATseq ps = interL (ps.map S.SAT) := by
  ext θ; simp

@[simp] theorem InQ_nil : S.InQ [] := by simp [InQ]

theorem InQ_append {ps qs : List P} : S.InQ (ps ++ qs) ↔ S.InQ ps ∧ S.InQ qs := by
  simp only [InQ, List.mem_append]
  constructor
  · intro h; exact ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩
  · rintro ⟨h₁, h₂⟩ p (hp | hp)
    exacts [h₁ p hp, h₂ p hp]

theorem InQ_singleton {p : P} : S.InQ [p] ↔ p ∈ S.Q := by simp [InQ]

theorem SAT_mem_SATQ {p : P} (hp : p ∈ S.Q) : S.SAT p ∈ S.SATQ := ⟨p, hp, rfl⟩

/-- Every list of members of `SAT_𝒬` comes from a list of tasks in `𝒬`. -/
theorem exists_tasks_of_sets :
    ∀ As : List (Set Θ), (∀ A ∈ As, A ∈ S.SATQ) → ∃ ps : List P, S.InQ ps ∧ ps.map S.SAT = As
  | [], _ => ⟨[], by simp⟩
  | A :: As, h => by
    obtain ⟨p, hp, rfl⟩ := h A (by simp)
    obtain ⟨ps, hps, hmap⟩ := exists_tasks_of_sets As (fun B hB => h B (by simp [hB]))
    refine ⟨p :: ps, ?_, by simp [hmap]⟩
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    exacts [hp, hps q hq]

/-- `SAT_∩` is exactly the set of all `SAT_{1:t}` for non-empty task sequences from `𝒬`. -/
theorem mem_SATcap_iff {B : Set Θ} :
    B ∈ S.SATcap ↔ ∃ ps : List P, ps ≠ [] ∧ S.InQ ps ∧ B = S.SATseq ps := by
  constructor
  · rintro ⟨As, hne, hAs, rfl⟩
    obtain ⟨ps, hps, rfl⟩ := exists_tasks_of_sets As hAs
    exact ⟨ps, by simpa using hne, hps, (SATseq_eq_interL ps).symm⟩
  · rintro ⟨ps, hne, hps, rfl⟩
    refine ⟨ps.map S.SAT, by simpa using hne, ?_, SATseq_eq_interL ps⟩
    intro A hA
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hA
    exact SAT_mem_SATQ (hps p hp)

theorem SATseq_mem_SATcap {ps : List P} (hne : ps ≠ []) (hps : S.InQ ps) :
    S.SATseq ps ∈ S.SATcap := mem_SATcap_iff.2 ⟨ps, hne, hps, rfl⟩

theorem SATQ_subset_SATcap : S.SATQ ⊆ S.SATcap := by
  rintro _ ⟨p, hp, rfl⟩
  exact mem_SATcap_iff.2 ⟨[p], by simp, InQ_singleton.2 hp, by simp⟩

/-- `SAT_∩` is closed under binary intersection. -/
theorem inter_mem_SATcap {A B : Set Θ} (hA : A ∈ S.SATcap) (hB : B ∈ S.SATcap) :
    A ∩ B ∈ S.SATcap := by
  obtain ⟨ps, hne, hps, rfl⟩ := mem_SATcap_iff.1 hA
  obtain ⟨qs, -, hqs, rfl⟩ := mem_SATcap_iff.1 hB
  exact mem_SATcap_iff.2 ⟨ps ++ qs, by simp [hne], InQ_append.2 ⟨hps, hqs⟩,
    (SATseq_append ps qs).symm⟩

end Setting

/-- **Definitions 3 and 6.** A (possibly idealized) CL algorithm with information space `I`
reading inputs of type `X`, together with its initialisation `(θ₀, I₀)`.

* `X := P` gives a CL algorithm `Â_θ, Â_I : Θ × ℐ × 𝒫(𝒴)^𝒳 → Θ, ℐ` (Definition 3);
* `X := Set Θ` gives an Idealized CL algorithm `𝒜_θ, 𝒜_I : Θ × ℐ × SAT_𝒬 → Θ, ℐ`
  (Definition 6; we allow arbitrary sets as inputs and only ever feed it members of `SAT_𝒬`). -/
structure CLAlg (Θ : Type u) (I : Type w) (X : Type v) where
  /-- `Â_θ` -/
  Aθ : Θ → I → X → Θ
  /-- `Â_I` -/
  AI : Θ → I → X → I
  /-- `θ₀` -/
  θ₀ : Θ
  /-- `I₀` -/
  I₀ : I

namespace CLAlg

variable {Θ : Type u} {I : Type w} {X : Type v} (𝒜 : CLAlg Θ I X)

/-- One step of the recursion in Definition 3:
`θ_t = Â_θ(θ_{t-1}, I_{t-1}, x_t)` and `I_t = Â_I(θ_t, I_{t-1}, x_t)`. -/
def step (s : Θ × I) (x : X) : Θ × I :=
  (𝒜.Aθ s.1 s.2 x, 𝒜.AI (𝒜.Aθ s.1 s.2 x) s.2 x)

/-- Run the algorithm from state `s` on the inputs `xs` (in order). -/
def runFrom (s : Θ × I) (xs : List X) : Θ × I := xs.foldl 𝒜.step s

/-- `(θ_t, I_t)` after processing `x_1, …, x_t` from `(θ₀, I₀)` (Remark 6: `θ_t = B_θ({P̂_i}_{i ≤ t})`). -/
def run (xs : List X) : Θ × I := 𝒜.runFrom (𝒜.θ₀, 𝒜.I₀) xs

@[simp] theorem run_nil : 𝒜.run [] = (𝒜.θ₀, 𝒜.I₀) := rfl

theorem runFrom_append (s : Θ × I) (xs ys : List X) :
    𝒜.runFrom s (xs ++ ys) = 𝒜.runFrom (𝒜.runFrom s xs) ys := by
  simp [runFrom, List.foldl_append]

theorem run_append (xs ys : List X) : 𝒜.run (xs ++ ys) = 𝒜.runFrom (𝒜.run xs) ys :=
  𝒜.runFrom_append _ xs ys

@[simp] theorem runFrom_nil (s : Θ × I) : 𝒜.runFrom s [] = s := rfl

@[simp] theorem runFrom_cons (s : Θ × I) (x : X) (xs : List X) :
    𝒜.runFrom s (x :: xs) = 𝒜.runFrom (𝒜.step s x) xs := rfl

theorem run_concat (xs : List X) (x : X) : 𝒜.run (xs ++ [x]) = 𝒜.step (𝒜.run xs) x := by
  rw [run_append]; rfl

@[simp] theorem step_fst (s : Θ × I) (x : X) : (𝒜.step s x).1 = 𝒜.Aθ s.1 s.2 x := rfl

@[simp] theorem step_snd (s : Θ × I) (x : X) :
    (𝒜.step s x).2 = 𝒜.AI (𝒜.Aθ s.1 s.2 x) s.2 x := rfl

end CLAlg

variable {Θ : Type u} {P : Type v} {I : Type w}

/-- **Definition 5 (Optimality), verbatim.**

(i) for any sequence `{P̂_t}_{t=1}^T` in `𝒬`, `𝒞(θ_t, P̂_i) = 1` for all `i ≤ t` and all `t ≤ T`;
(ii) for any fixed `θ', I'`: `Â_θ(θ', I', P̂) = Â_θ(θ', I', Q̂)` and `Â_I(θ', I', P̂) = Â_I(θ', I', Q̂)`
     whenever `SAT(Q̂) = SAT(P̂)`, for `P̂, Q̂ ∈ 𝒬`.

Since every prefix of a sequence in `𝒬` is itself a sequence in `𝒬`, (i) is equivalent to:
for every finite list `ps` of tasks in `𝒬`, `θ_{|ps|} ∈ SAT_{1:|ps|}`. -/
def Optimal (S : Setting Θ P) (𝒜 : CLAlg Θ I P) : Prop :=
  (∀ ps : List P, S.InQ ps → (𝒜.run ps).1 ∈ S.SATseq ps) ∧
  (∀ (θ' : Θ) (I' : I) (p q : P), p ∈ S.Q → q ∈ S.Q → S.SAT p = S.SAT q →
      𝒜.Aθ θ' I' p = 𝒜.Aθ θ' I' q ∧ 𝒜.AI θ' I' p = 𝒜.AI θ' I' q)

/-- **Definition 7 (Optimal Idealized CL).** `θ_t ∈ SAT_{1:t}` for every sequence of sets
`SAT_1, …, SAT_t` drawn from `SAT_𝒬`. -/
def OptimalIdealized (S : Setting Θ P) (𝒜 : CLAlg Θ I (Set Θ)) : Prop :=
  ∀ As : List (Set Θ), (∀ A ∈ As, A ∈ S.SATQ) → (𝒜.run As).1 ∈ interL As

/-- **Repair (not in the paper).** *Weak optimality*: `θ_t ∈ SAT_{1:t}` is only demanded when
`SAT_{1:t} ≠ ∅`. This is the reading under which the search-to-decision arguments of Lemma 2
become meaningful (see `OptimalCL.Hardness`). Condition (ii) is kept unchanged. -/
def WeaklyOptimal (S : Setting Θ P) (𝒜 : CLAlg Θ I P) : Prop :=
  (∀ ps : List P, S.InQ ps → (S.SATseq ps).Nonempty → (𝒜.run ps).1 ∈ S.SATseq ps) ∧
  (∀ (θ' : Θ) (I' : I) (p q : P), p ∈ S.Q → q ∈ S.Q → S.SAT p = S.SAT q →
      𝒜.Aθ θ' I' p = 𝒜.Aθ θ' I' q ∧ 𝒜.AI θ' I' p = 𝒜.AI θ' I' q)

theorem Optimal.weaklyOptimal {S : Setting Θ P} {𝒜 : CLAlg Θ I P} (h : Optimal S 𝒜) :
    WeaklyOptimal S 𝒜 :=
  ⟨fun ps hps _ => h.1 ps hps, h.2⟩

end OptimalCL
