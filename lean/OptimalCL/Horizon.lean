/-
# Memory growth with the number of tasks (clause tasks)

`OptimalCL.Title` shows that on clause tasks over `n` Boolean variables every weakly optimal CL
algorithm needs about `2ⁿ` bits of state, using histories of up to `2ⁿ` clauses. Here we bound the
memory needed after a given number `T` of tasks, and show that a fixed memory budget forces
forgetting.

* `clauses_horizon_injOn`, `clauses_horizon_states`: the `C(2ⁿ, T)` histories
  `avoidAll Z = (x ≠ z)_{z ∈ Z}` with `|Z| = T`, each of length exactly `T`, lead a weakly optimal
  algorithm to pairwise distinct states.
* `clauses_horizon_card`, `clauses_horizon_bits`: hence `C(2ⁿ, T) ≤ 2ⁿ · |ℐ|`, and
  `2^(n T) ≤ T^T · 2ⁿ · |ℐ|` for `T ≤ 2ⁿ`; that is, `log₂ |ℐ| ≥ T (n − log₂ T) − n`.
* `clauses_forced_forgetting`, `clauses_forced_forgetting_bits`: conversely, *any* CL algorithm
  (no optimality assumed) with `2ⁿ · |ℐ| < C(2ⁿ, T)` outputs an infeasible parameter on some
  satisfiable clause sequence of length at most `T + 2ⁿ`.

The binomial estimate `N^T ≤ T^T · C(N, T)` for `T ≤ N` is `pow_le_pow_mul_choose`.
-/
import OptimalCL.Title

namespace OptimalCL

universe u v w

open Setting CLAlg
open scoped Nat

/-! ### A binomial estimate -/

/-- `N^T ≤ T^T · C(N, T)` for `T ≤ N`, i.e. `C(N, T) ≥ (N / T)^T`. -/
theorem pow_le_pow_mul_choose {N T : ℕ} (h : T ≤ N) : N ^ T ≤ T ^ T * N.choose T := by
  have e1 : N ^ T * T ! = ∏ i ∈ Finset.range T, (N * (T - i)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
  have e2 : T ^ T * N.descFactorial T = ∏ i ∈ Finset.range T, (T * (N - i)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      ← Nat.descFactorial_eq_prod_range]
  have key : N ^ T * T ! ≤ T ^ T * N.descFactorial T := by
    rw [e1, e2]
    refine Finset.prod_le_prod fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hiN : i ≤ N := by omega
    zify [hi.le, hiN]
    have h1 : (0 : ℤ) ≤ i := by positivity
    have h2 : (T : ℤ) ≤ N := by exact_mod_cast h
    nlinarith [mul_nonneg h1 (sub_nonneg.2 h2)]
  rw [Nat.descFactorial_eq_factorial_mul_choose] at key
  refine le_of_mul_le_mul_right ?_ (Nat.factorial_pos T)
  calc N ^ T * T ! ≤ T ^ T * (T ! * N.choose T) := key
    _ = T ^ T * N.choose T * T ! := by ring

/-! ### Forgetting is forced when two histories share a state -/

section forgetting

variable {Θ : Type u} {P : Type v} {I : Type w} {S : Setting Θ P} {𝒜 : CLAlg Θ I P}

/-- **Forced forgetting (new).** If two histories `H`, `H'` lead *any* CL algorithm to the same
state, and a continuation `G` meets neither `SAT(H) ∩ SAT(H')`, then after `H ++ G` or after
`H' ++ G` the algorithm outputs a parameter outside the solution set. No optimality is assumed. -/
theorem forgets_of_same_state {H H' G : List P} (hs : 𝒜.run H = 𝒜.run H')
    (h₃ : S.SATseq H ∩ S.SATseq H' ∩ S.SATseq G = ∅) :
    (𝒜.run (H ++ G)).1 ∉ S.SATseq (H ++ G) ∨ (𝒜.run (H' ++ G)).1 ∉ S.SATseq (H' ++ G) := by
  by_contra hc
  rw [not_or, not_not, not_not] at hc
  obtain ⟨m₁, m₂⟩ := hc
  have e : 𝒜.run (H ++ G) = 𝒜.run (H' ++ G) := by rw [run_append, run_append, hs]
  rw [e, SATseq_append] at m₁
  rw [SATseq_append] at m₂
  have hm : (𝒜.run (H' ++ G)).1 ∈ S.SATseq H ∩ S.SATseq H' ∩ S.SATseq G := ⟨⟨m₁.1, m₂.1⟩, m₂.2⟩
  rw [h₃] at hm
  exact hm

end forgetting

/-! ### Clause histories that exclude a set of assignments -/

variable {I : Type w} {n : ℕ}

/-- The CNF `⋀_{z ∈ Z} (x ≠ z)`: one clause per point of `Z`. Its solution set is `Θ \ Z`. -/
noncomputable def avoidAll (Z : Finset (Fin n → Bool)) : List (Clause n) := Z.toList.map avoid

theorem length_avoidAll (Z : Finset (Fin n → Bool)) : (avoidAll Z).length = Z.card := by
  simp [avoidAll]

theorem SATseq_avoidAll (Z : Finset (Fin n → Bool)) :
    (clauses n).SATseq (avoidAll Z) = ((Z : Set (Fin n → Bool)))ᶜ := by
  ext θ
  simp only [mem_SATseq, avoidAll, List.mem_map, Finset.mem_toList, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Set.mem_compl_iff, Finset.mem_coe]
  constructor
  · intro h hθ; exact (avoid_eval θ θ).1 (h θ hθ) rfl
  · intro hθ z hz; exact (avoid_eval θ z).2 fun e => hθ (e ▸ hz)

theorem card_assignments (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by simp

/-! ### Memory after `T` tasks -/

/-- **Memory after `T` tasks (new).** For any weakly optimal algorithm on clause tasks, the
histories `avoidAll Z` with `|Z| = T` (each of length exactly `T`) lead to pairwise distinct
states. -/
theorem clauses_horizon_injOn {𝒜 : CLAlg (Fin n → Bool) I (Clause n)}
    (hw : WeaklyOptimal (clauses n) 𝒜) (T : ℕ) :
    Set.InjOn (fun Z => 𝒜.run (avoidAll Z))
      (Finset.powersetCard T (Finset.univ : Finset (Fin n → Bool)) : Set (Finset (Fin n → Bool))) := by
  intro Z hZ Z' hZ' h
  rw [Finset.mem_coe, Finset.mem_powersetCard] at hZ hZ'
  have hc := comparable_of_run_eq (clauses_expressive n) hw (clauses_InQ _) (clauses_InQ _) h
  rw [SATseq_avoidAll, SATseq_avoidAll, Set.compl_subset_compl, Set.compl_subset_compl,
    Finset.coe_subset, Finset.coe_subset] at hc
  rcases hc with hc | hc
  · exact (Finset.eq_of_subset_of_card_le hc (by rw [hZ.2, hZ'.2])).symm
  · exact Finset.eq_of_subset_of_card_le hc (by rw [hZ.2, hZ'.2])

/-- **Memory after `T` tasks, counted (new).** A weakly optimal algorithm on clause tasks reaches at
least `C(2ⁿ, T)` distinct states after exactly `T` tasks. -/
theorem clauses_horizon_states {𝒜 : CLAlg (Fin n → Bool) I (Clause n)}
    (hw : WeaklyOptimal (clauses n) 𝒜) (T : ℕ) :
    ((2 ^ n).choose T : ℕ∞) ≤ {s | ∃ H : List (Clause n), H.length = T ∧ 𝒜.run H = s}.encard := by
  have hS : ((Finset.powersetCard T (Finset.univ : Finset (Fin n → Bool)) :
      Set (Finset (Fin n → Bool)))).encard = (2 ^ n).choose T := by
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_powersetCard, Finset.card_univ,
      card_assignments]
  rw [← hS, ← (clauses_horizon_injOn hw T).encard_image]
  refine Set.encard_le_encard ?_
  rintro _ ⟨Z, hZ, rfl⟩
  exact ⟨avoidAll Z, by rw [length_avoidAll]; exact (Finset.mem_powersetCard.1 hZ).2, rfl⟩

/-- **Memory after `T` tasks, in states (new).** `C(2ⁿ, T) ≤ 2ⁿ · |ℐ|`. -/
theorem clauses_horizon_card [Fintype I] {𝒜 : CLAlg (Fin n → Bool) I (Clause n)}
    (hw : WeaklyOptimal (clauses n) 𝒜) (T : ℕ) :
    (2 ^ n).choose T ≤ 2 ^ n * Fintype.card I := by
  have := Finset.card_le_card_of_injOn (fun Z => 𝒜.run (avoidAll Z))
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (clauses_horizon_injOn hw T)
  rwa [Finset.card_powersetCard, Finset.card_univ, Finset.card_univ, Fintype.card_prod,
    card_assignments] at this

/-- **Memory after `T` tasks, in bits (new).** For `T ≤ 2ⁿ`, `2^(n T) ≤ T^T · 2ⁿ · |ℐ|`; that is,
the information state carries at least `T (n − log₂ T) − n` bits. -/
theorem clauses_horizon_bits [Fintype I] {𝒜 : CLAlg (Fin n → Bool) I (Clause n)}
    (hw : WeaklyOptimal (clauses n) 𝒜) {T : ℕ} (hT : T ≤ 2 ^ n) :
    2 ^ (n * T) ≤ T ^ T * (2 ^ n * Fintype.card I) :=
  calc 2 ^ (n * T) = (2 ^ n) ^ T := by rw [pow_mul]
    _ ≤ T ^ T * (2 ^ n).choose T := pow_le_pow_mul_choose hT
    _ ≤ T ^ T * (2 ^ n * Fintype.card I) := Nat.mul_le_mul_left _ (clauses_horizon_card hw T)

/-! ### Forced forgetting under a fixed memory budget -/

/-- **Forced forgetting under a fixed budget (new).** Let `𝒜` be *any* CL algorithm on clause tasks
over `n` variables (no optimality assumed) with `2ⁿ · |ℐ| < C(2ⁿ, T)`. Then on some satisfiable
clause sequence of length at most `T + 2ⁿ`, it outputs a parameter that violates an earlier
clause. Concretely the sequence is `avoidAll Z ++ G` or `avoidAll Z' ++ G` with `|Z| = |Z'| = T`
and `SAT(G) = Z ∆ Z'`. -/
theorem clauses_forced_forgetting [Fintype I] (𝒜 : CLAlg (Fin n → Bool) I (Clause n)) {T : ℕ}
    (hT : 2 ^ n * Fintype.card I < (2 ^ n).choose T) :
    ∃ H : List (Clause n), H.length ≤ T + 2 ^ n ∧ ((clauses n).SATseq H).Nonempty ∧
      (𝒜.run H).1 ∉ (clauses n).SATseq H := by
  classical
  have hc : (Finset.univ : Finset ((Fin n → Bool) × I)).card <
      (Finset.powersetCard T (Finset.univ : Finset (Fin n → Bool))).card := by
    rwa [Finset.card_powersetCard, Finset.card_univ, Finset.card_univ, Fintype.card_prod,
      card_assignments]
  obtain ⟨Z, hZ, Z', hZ', hne, hs⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f := fun Z => 𝒜.run (avoidAll Z)) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  rw [Finset.mem_powersetCard] at hZ hZ'
  obtain ⟨x, hxZ', hxZ⟩ := Finset.not_subset.1 fun h : Z' ⊆ Z =>
    hne (Finset.eq_of_subset_of_card_le h (by rw [hZ.2, hZ'.2])).symm
  obtain ⟨y, hyZ, hyZ'⟩ := Finset.not_subset.1 fun h : Z ⊆ Z' =>
    hne (Finset.eq_of_subset_of_card_le h (by rw [hZ.2, hZ'.2]))
  have hG : (clauses n).SATseq (avoidAll (symmDiff Z Z')ᶜ) = ↑(symmDiff Z Z') := by
    rw [SATseq_avoidAll, Finset.coe_compl, compl_compl]
  have hGlen : (avoidAll (symmDiff Z Z')ᶜ).length ≤ 2 ^ n := by
    rw [length_avoidAll, ← card_assignments n]
    exact Finset.card_le_univ _
  have h₃ : (clauses n).SATseq (avoidAll Z) ∩ (clauses n).SATseq (avoidAll Z') ∩
      (clauses n).SATseq (avoidAll (symmDiff Z Z')ᶜ) = ∅ := by
    rw [SATseq_avoidAll, SATseq_avoidAll, hG]
    ext θ
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_symmDiff,
      Set.mem_empty_iff_false, iff_false]
    tauto
  rcases forgets_of_same_state hs h₃ with h | h
  · refine ⟨_, ?_, ⟨x, ?_⟩, h⟩
    · rw [List.length_append, length_avoidAll, hZ.2]; omega
    · rw [SATseq_append, SATseq_avoidAll, hG]
      exact ⟨hxZ, Finset.mem_symmDiff.2 (Or.inr ⟨hxZ', hxZ⟩)⟩
  · refine ⟨_, ?_, ⟨y, ?_⟩, h⟩
    · rw [List.length_append, length_avoidAll, hZ'.2]; omega
    · rw [SATseq_append, SATseq_avoidAll, hG]
      exact ⟨hyZ', Finset.mem_symmDiff.2 (Or.inl ⟨hyZ, hyZ'⟩)⟩

/-- **Forced forgetting, in bits (new).** If `T ≤ 2ⁿ` and `T^T · 2ⁿ · |ℐ| < 2^(n T)` (roughly:
fewer than `T (n − log₂ T) − n` bits of information state), then any CL algorithm on clause tasks
outputs an infeasible parameter on some satisfiable sequence of length at most `T + 2ⁿ`. -/
theorem clauses_forced_forgetting_bits [Fintype I] (𝒜 : CLAlg (Fin n → Bool) I (Clause n))
    {T : ℕ} (hT : T ≤ 2 ^ n) (hB : T ^ T * (2 ^ n * Fintype.card I) < 2 ^ (n * T)) :
    ∃ H : List (Clause n), H.length ≤ T + 2 ^ n ∧ ((clauses n).SATseq H).Nonempty ∧
      (𝒜.run H).1 ∉ (clauses n).SATseq H := by
  refine clauses_forced_forgetting 𝒜 (lt_of_not_ge fun hle => hB.not_ge ?_)
  calc 2 ^ (n * T) = (2 ^ n) ^ T := by rw [pow_mul]
    _ ≤ T ^ T * (2 ^ n).choose T := pow_le_pow_mul_choose hT
    _ ≤ T ^ T * (2 ^ n * Fintype.card I) := Nat.mul_le_mul_left _ hle

/-- Weak optimality is incompatible with a too-small state space: the contrapositive of
`clauses_forced_forgetting`, recovering `clauses_horizon_card` without counting states. -/
theorem not_weaklyOptimal_of_card_lt [Fintype I] (𝒜 : CLAlg (Fin n → Bool) I (Clause n)) {T : ℕ}
    (hT : 2 ^ n * Fintype.card I < (2 ^ n).choose T) : ¬ WeaklyOptimal (clauses n) 𝒜 := by
  intro hw
  obtain ⟨H, -, hne, hout⟩ := clauses_forced_forgetting 𝒜 hT
  exact hout (hw.1 H (clauses_InQ H) hne)

end OptimalCL
