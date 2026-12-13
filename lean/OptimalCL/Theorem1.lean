/-
# Theorem 1, Corollary 1 and Example 1

**Theorem 1 (paper).** *If `𝒬` and `𝒞` are such that `SAT_𝒬 ⊇ S` or `SAT_∩ ⊇ S` where `S` is the set
of tropical hypersurfaces or the set of polytopes on `Θ`, then optimal CL is NP-hard.*

**Verdict: vacuous under the paper's own definitions.** Both families contain two disjoint sets.
By `not_optimal_of_disjoint` no CL algorithm is optimal (Definition 5) under either hypothesis, so
"optimal CL" is an empty class of algorithms and Theorem 1 says nothing about any algorithm.
We prove this below for

* polytopes (convex hulls of finite sets) in any non-trivial real vector space
  (`theorem1_vacuous_polytopes`),
* tropical hypersurfaces in `ℝⁿ⁺¹` (`theorem1_vacuous_tropical`),
* the setting of **Example 1** (linear models with the `ε`-tube criterion and `𝒬` = all empirical
  measures), which the paper presents as a concrete instance of Theorem 1
  (`example1_no_optimal`).

Not formalised (outside the scope of Mathlib): NP-hardness itself. Two further remarks, recorded
in `PROOF_CHECK.md`: (1) deciding whether two polytopes (or polyhedra in Example 1) intersect is a
linear-feasibility problem and is solvable in polynomial time; the cited results of Tiwary (2008)
concern *computing* a vertex/facet description of the intersection, not deciding emptiness;
(2) Theobald (2006) does show NP-hardness of deciding non-emptiness of an intersection of tropical
hypersurfaces when the number of hypersurfaces is part of the input.
-/
import OptimalCL.Hardness

namespace OptimalCL

universe u v w

variable {P : Type v} {I : Type w}

open Setting

/-! ### Polytopes -/

/-- A polytope: the convex hull of a finite set of points. -/
def IsPolytope {E : Type u} [AddCommGroup E] [Module ℝ E] (K : Set E) : Prop :=
  ∃ s : Finset E, K = convexHull ℝ (s : Set E)

theorem isPolytope_singleton {E : Type u} [AddCommGroup E] [Module ℝ E] (x : E) :
    IsPolytope ({x} : Set E) := ⟨{x}, by simp⟩

/-- **Theorem 1 (polytope case) is vacuous**: if `SAT_𝒬` or `SAT_∩` contains every polytope, no CL
algorithm is optimal. -/
theorem theorem1_vacuous_polytopes {E : Type u} [AddCommGroup E] [Module ℝ E] [Nontrivial E]
    (S : Setting E P) (hS : {K | IsPolytope K} ⊆ S.SATQ ∨ {K | IsPolytope K} ⊆ S.SATcap)
    (𝒜 : CLAlg E I P) : ¬ Optimal S 𝒜 := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne E
  have hcap : {K | IsPolytope K} ⊆ S.SATcap := by
    rcases hS with h | h
    · exact h.trans SATQ_subset_SATcap
    · exact h
  exact not_optimal_of_disjoint (hcap (isPolytope_singleton x)) (hcap (isPolytope_singleton y))
    (Set.disjoint_singleton.2 hxy) 𝒜

/-! ### Tropical hypersurfaces -/

/-- A tropical polynomial `x ↦ max_{k < m} (c_k + ⟨α_k, x⟩)` on `ℝⁿ`, given by its terms. -/
structure TropPoly (n : ℕ) where
  /-- number of terms -/
  m : ℕ
  /-- coefficients -/
  c : Fin m → ℝ
  /-- exponent vectors -/
  α : Fin m → Fin n → ℕ

namespace TropPoly

variable {n : ℕ}

/-- Value of the `k`-th term at `x`. -/
def term (f : TropPoly n) (k : Fin f.m) (x : Fin n → ℝ) : ℝ := f.c k + ∑ i, (f.α k i : ℝ) * x i

/-- The tropical hypersurface of `f`: the points where the maximum is attained at least twice. -/
def hypersurface (f : TropPoly n) : Set (Fin n → ℝ) :=
  {x | ∃ k l : Fin f.m, k ≠ l ∧ (∀ r, f.term r x ≤ f.term k x) ∧ (∀ r, f.term r x ≤ f.term l x)}

/-- `max(x₀, a)`; its tropical hypersurface is the hyperplane `{x₀ = a}`. -/
def line (n : ℕ) (a : ℝ) : TropPoly (n + 1) where
  m := 2
  c := ![0, a]
  α := ![Pi.single 0 1, 0]

theorem eq_of_mem_line {n : ℕ} {a : ℝ} {x : Fin (n + 1) → ℝ}
    (hx : x ∈ (line n a).hypersurface) : x 0 = a := by
  obtain ⟨k, l, hkl, hk, hl⟩ := hx
  let i0 : Fin (line n a).m := ⟨0, by simp [line]⟩
  let i1 : Fin (line n a).m := ⟨1, by simp [line]⟩
  have t0 : (line n a).term i0 x = x 0 := by
    simp [i0, term, line, Pi.single_apply]
  have t1 : (line n a).term i1 x = a := by
    simp [i1, term, line]
  have h01 : ∀ r : Fin (line n a).m, r = i0 ∨ r = i1 := by
    rintro ⟨r, hr⟩
    have hr2 : r < 2 := hr
    interval_cases r
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hk0 := hk i0; have hk1 := hk i1; have hl0 := hl i0; have hl1 := hl i1
  rcases h01 k with rfl | rfl <;> rcases h01 l with rfl | rfl
  · exact absurd rfl hkl
  · linarith
  · linarith
  · exact absurd rfl hkl

end TropPoly

/-- A tropical hypersurface in `ℝⁿ`. -/
def IsTropicalHypersurface {n : ℕ} (H : Set (Fin n → ℝ)) : Prop :=
  ∃ f : TropPoly n, H = f.hypersurface

/-- **Theorem 1 (tropical case) is vacuous**: if `SAT_𝒬` or `SAT_∩` contains every tropical
hypersurface in `ℝⁿ⁺¹`, no CL algorithm is optimal. -/
theorem theorem1_vacuous_tropical {n : ℕ} (S : Setting (Fin (n + 1) → ℝ) P)
    (hS : {H | IsTropicalHypersurface H} ⊆ S.SATQ ∨ {H | IsTropicalHypersurface H} ⊆ S.SATcap)
    (𝒜 : CLAlg (Fin (n + 1) → ℝ) I P) : ¬ Optimal S 𝒜 := by
  have hcap : {H | IsTropicalHypersurface H} ⊆ S.SATcap := by
    rcases hS with h | h
    · exact h.trans SATQ_subset_SATcap
    · exact h
  refine not_optimal_of_disjoint (hcap ⟨TropPoly.line n 0, rfl⟩) (hcap ⟨TropPoly.line n 1, rfl⟩)
    (Set.disjoint_left.2 fun x h0 h1 => ?_) 𝒜
  have := (TropPoly.eq_of_mem_line h0).symm.trans (TropPoly.eq_of_mem_line h1)
  norm_num at this

/-- **Corollary 1 (paper)** has the same hypothesis shape (`SAT_𝒬 ⊇ S` for a family `S` whose
intersection problem is at least as hard as for polytopes). Any such family that contains two
disjoint sets again rules out every optimal algorithm. -/
theorem corollary1_vacuous {Θ : Type u} (S : Setting Θ P) (F : Set (Set Θ)) (hF : F ⊆ S.SATQ)
    {A B : Set Θ} (hA : A ∈ F) (hB : B ∈ F) (hAB : Disjoint A B) (𝒜 : CLAlg Θ I P) :
    ¬ Optimal S 𝒜 :=
  not_optimal_of_disjoint (SATQ_subset_SATcap (hF hA)) (SATQ_subset_SATcap (hF hB)) hAB 𝒜

/-! ### Example 1 -/

/-- **Example 1.** Linear models `θ ∈ ℝᵈ`; a task is a non-empty data set `{(x_i, y_i)}` (an empirical
measure); `𝒞(θ, P̂) = 1` iff `|y_i − θᵀx_i| ≤ ε` for all `i`. -/
def example1 (d : ℕ) (ε : ℝ) : Setting (Fin d → ℝ) (List ((Fin d → ℝ) × ℝ)) where
  C θ D := ∀ z ∈ D, |z.2 - ∑ i, θ i * z.1 i| ≤ ε
  Q := {D | D ≠ []}

/-- **Example 1 admits no optimal CL algorithm** (for any `ε` and any dimension `d ≥ 1`): the
single-observation tasks `{(e₀, 0)}` and `{(e₀, 2ε + 1)}` have disjoint solution sets. -/
theorem example1_no_optimal (n : ℕ) (ε : ℝ)
    (𝒜 : CLAlg (Fin (n + 1) → ℝ) I (List ((Fin (n + 1) → ℝ) × ℝ))) :
    ¬ Optimal (example1 (n + 1) ε) 𝒜 := by
  set e : Fin (n + 1) → ℝ := Pi.single 0 1
  have he : ∀ θ : Fin (n + 1) → ℝ, ∑ i, θ i * e i = θ 0 := by
    intro θ; simp [e, Pi.single_apply]
  refine not_optimal_of_disjoint
    (SATQ_subset_SATcap (SAT_mem_SATQ (p := [(e, 0)]) (by simp [example1])))
    (SATQ_subset_SATcap (SAT_mem_SATQ (p := [(e, 2 * ε + 1)]) (by simp [example1])))
    (Set.disjoint_left.2 fun θ h₁ h₂ => ?_) 𝒜
  simp only [mem_SAT, example1, List.mem_singleton, forall_eq, he] at h₁ h₂
  rw [abs_le] at h₁ h₂
  linarith [h₁.1, h₂.2]

end OptimalCL
