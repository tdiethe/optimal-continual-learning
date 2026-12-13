/-
# Definition 8 and Lemma 3: equivalence sets

**Definition 8.** `S(θ) = {A ∈ SAT_𝒬 : θ ∈ A}` and `E(θ) = ⋂_{A ∈ S(θ)} A`.

**Lemma 3 (paper; Supp. Propositions 5 and 6).** For arbitrary `E(θ), E(θ')` and `A ∈ SAT_𝒬`:
1. `θ' ∈ E(θ) ⇔ E(θ) = E(θ')`;
2. if `θ' ∉ E(θ)` then `E(θ) ∩ E(θ') = ∅`;
3. either `E(θ) ⊆ A` or `E(θ) ∩ A = ∅`.

**Verdict: false in general.** The proof of Supp. Proposition 5 says "`θ' ∈ E(θ)` … In other words,
`θ' ∈ A ⇔ θ ∈ A` for all `A ∈ SAT_𝒬`". Only `θ ∈ A ⇒ θ' ∈ A` follows; `θ'` may lie in *more* sets
than `θ`. So `E(θ)` is the *up-set* `{θ' : S(θ) ⊆ S(θ')}` of a preorder, not an equivalence class.
With two nested solution sets (`SAT_𝒬 = {Θ, {θ₀}}`, which occurs, e.g., in Example 1 whenever one
data set's tube contains another's) all three bullet points fail (`lemma3_bullet{1,2,3}_false`).
The counterexample setting admits an optimal CL algorithm (`nested_optimal`), so the failure is
not an artefact of vacuity.

**What is true** (`E_mono`, `E_subset_of_mem`, `E_eq_iff`): `θ' ∈ E(θ) ⇒ E(θ') ⊆ E(θ)`,
`θ ∈ A ⇒ E(θ) ⊆ A`, and `E(θ) = E(θ') ⇔ θ' ∈ E(θ) ∧ θ ∈ E(θ')`.

**Repair.** Replace `E(θ)` by the genuine equivalence class
`[θ] = {θ' : ∀ A ∈ SAT_𝒬, θ' ∈ A ⇔ θ ∈ A}`; all three statements of Lemma 3 then hold
(`cls_mem_iff`, `cls_disjoint`, `cls_subset_or_disjoint`).
-/
import OptimalCL.Hardness

namespace OptimalCL

universe u v w

variable {Θ : Type u} {P : Type v}

namespace Setting

variable (S : Setting Θ P)

/-- **Definition 8.** `S(θ) = {A ∈ SAT_𝒬 : θ ∈ A}`. -/
def Sθ (θ : Θ) : Set (Set Θ) := {A | A ∈ S.SATQ ∧ θ ∈ A}

/-- **Definition 8.** The "equivalence set" `E(θ) = ⋂_{A ∈ S(θ)} A`. -/
def E (θ : Θ) : Set Θ := ⋂₀ S.Sθ θ

/-- The genuine equivalence class of `θ` for "satisfies exactly the same tasks" (repair). -/
def Cls (θ : Θ) : Set Θ := {θ' | ∀ A ∈ S.SATQ, θ' ∈ A ↔ θ ∈ A}

variable {S}

theorem mem_E {θ θ' : Θ} : θ' ∈ S.E θ ↔ ∀ A ∈ S.SATQ, θ ∈ A → θ' ∈ A := by
  simp only [E, Sθ, Set.mem_sInter, Set.mem_ofPred_eq, and_imp]

theorem mem_E_self (θ : Θ) : θ ∈ S.E θ := mem_E.2 fun _ _ h => h

/-- Correct half of bullet 3: `θ ∈ A ∈ SAT_𝒬 ⇒ E(θ) ⊆ A`. -/
theorem E_subset_of_mem {θ : Θ} {A : Set Θ} (hA : A ∈ S.SATQ) (hθ : θ ∈ A) : S.E θ ⊆ A :=
  fun _ h => mem_E.1 h A hA hθ

/-- Correct half of bullet 1: `θ' ∈ E(θ) ⇒ E(θ') ⊆ E(θ)`. -/
theorem E_mono {θ θ' : Θ} (h : θ' ∈ S.E θ) : S.E θ' ⊆ S.E θ :=
  fun _ hx => mem_E.2 fun A hA hθ => mem_E.1 hx A hA (mem_E.1 h A hA hθ)

/-- What bullet 1 should say for the sets `E(θ)`. -/
theorem E_eq_iff {θ θ' : Θ} : S.E θ = S.E θ' ↔ θ' ∈ S.E θ ∧ θ ∈ S.E θ' := by
  constructor
  · intro h; exact ⟨h ▸ mem_E_self θ', h ▸ mem_E_self θ⟩
  · rintro ⟨h₁, h₂⟩; exact (E_mono h₂).antisymm (E_mono h₁)

/-! ### The repaired notion satisfies Lemma 3 -/

theorem mem_cls_self (θ : Θ) : θ ∈ S.Cls θ := fun _ _ => Iff.rfl

theorem cls_subset_E (θ : Θ) : S.Cls θ ⊆ S.E θ :=
  fun _ h => mem_E.2 fun A hA hθ => (h A hA).2 hθ

/-- Lemma 3, bullet 1, for equivalence classes. -/
theorem cls_mem_iff {θ θ' : Θ} : θ' ∈ S.Cls θ ↔ S.Cls θ = S.Cls θ' := by
  constructor
  · intro h; ext x
    exact ⟨fun hx A hA => (hx A hA).trans (h A hA).symm,
      fun hx A hA => (hx A hA).trans (h A hA)⟩
  · intro h; rw [h]; exact mem_cls_self θ'

/-- Lemma 3, bullet 2, for equivalence classes. -/
theorem cls_disjoint {θ θ' : Θ} (h : θ' ∉ S.Cls θ) : Disjoint (S.Cls θ) (S.Cls θ') := by
  refine Set.disjoint_left.2 fun x hx hx' => h fun A hA => ?_
  exact (hx' A hA).symm.trans (hx A hA)

/-- Lemma 3, bullet 3, for equivalence classes. -/
theorem cls_subset_or_disjoint (θ : Θ) {A : Set Θ} (hA : A ∈ S.SATQ) :
    S.Cls θ ⊆ A ∨ Disjoint (S.Cls θ) A := by
  by_cases hθ : θ ∈ A
  · exact Or.inl fun x hx => (hx A hA).2 hθ
  · exact Or.inr (Set.disjoint_left.2 fun x hx hxA => hθ ((hx A hA).1 hxA))

end Setting

/-! ### Counterexample to Lemma 3 -/

/-- Two nested tasks on `Θ = Bool`: `SAT(true) = Θ`, `SAT(false) = {false}`. -/
def nested : Setting Bool Bool where
  C θ p := p = true ∨ θ = false
  Q := Set.univ

open Setting

theorem nested_SATQ {A : Set Bool} : A ∈ nested.SATQ ↔ A = Set.univ ∨ A = {false} := by
  constructor
  · rintro ⟨p, -, rfl⟩
    cases p
    · right; ext θ; simp [nested, SAT]
    · left; ext θ; simp [nested, SAT]
  · rintro (rfl | rfl)
    · exact ⟨true, trivial, by ext θ; simp [nested, SAT]⟩
    · exact ⟨false, trivial, by ext θ; simp [nested, SAT]⟩

theorem nested_E_true : nested.E true = Set.univ := by
  ext θ; simp only [mem_E, nested_SATQ, Set.mem_univ, iff_true]
  rintro A (rfl | rfl) h
  · trivial
  · simp at h

theorem nested_E_false : nested.E false = {false} := by
  apply (E_subset_of_mem (nested_SATQ.2 (Or.inr rfl)) rfl).antisymm
  rintro θ rfl; exact mem_E_self _

/-- Lemma 3, bullet 1 is false: `false ∈ E(true)` but `E(true) ≠ E(false)`. -/
theorem lemma3_bullet1_false :
    ¬ ∀ θ θ' : Bool, θ' ∈ nested.E θ ↔ nested.E θ = nested.E θ' := by
  intro h
  have := (h true false).1 (by rw [nested_E_true]; trivial)
  rw [nested_E_true, nested_E_false] at this
  have h' : true ∈ ({false} : Set Bool) := this ▸ Set.mem_univ true
  simp at h'

/-- Lemma 3, bullet 2 is false: `true ∉ E(false)` but `E(false) ∩ E(true) = {false} ≠ ∅`. -/
theorem lemma3_bullet2_false :
    ¬ ∀ θ θ' : Bool, θ' ∉ nested.E θ → Disjoint (nested.E θ) (nested.E θ') := by
  intro h
  have := h false true (by rw [nested_E_false]; simp)
  rw [nested_E_false, nested_E_true] at this
  exact Set.disjoint_left.1 this rfl trivial

/-- Lemma 3, bullet 3 is false: for `A = {false} ∈ SAT_𝒬`, `E(true) = Θ` is neither contained in
nor disjoint from `A`. -/
theorem lemma3_bullet3_false :
    ¬ ∀ θ : Bool, ∀ A ∈ nested.SATQ, nested.E θ ⊆ A ∨ Disjoint (nested.E θ) A := by
  intro h
  rcases h true {false} (nested_SATQ.2 (Or.inr rfl)) with h' | h'
  · rw [nested_E_true] at h'
    have := h' (Set.mem_univ true); simp at this
  · rw [nested_E_true] at h'
    exact Set.disjoint_left.1 h' (Set.mem_univ false) rfl

/-- The counterexample is not vacuous: the constant algorithm `θ_t = false` is optimal. -/
theorem nested_optimal : Optimal nested ⟨fun _ _ _ => false, fun _ _ _ => (), false, ()⟩ := by
  refine ⟨fun ps _ => ?_, fun _ _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩
  have : (CLAlg.run ⟨fun _ _ _ => false, fun _ _ _ => (), false, ()⟩ ps).1 = false := by
    induction ps using List.reverseRecOn with
    | nil => rfl
    | append_singleton ps p _ => rw [CLAlg.run_concat]; rfl
  rw [this]; intro p _; exact Or.inr rfl

end OptimalCL
