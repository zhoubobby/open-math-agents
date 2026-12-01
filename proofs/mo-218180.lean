import OMAStatements.S_mo_218180
import Mathlib

open OMA.S_mo_218180 in
theorem OMA.solution : type_of% @OMA.S_mo_218180.main := by
  intro n
  refine ⟨fun v => ⟨?_, fun w => ?_⟩, fun t ht => ?_⟩
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [objective, smul_eq_mul]
    obtain rfl : b = 1 - a := by linarith
    have e : a • x + (1 - a) • y - vertex v = a • (x - vertex v) + (1 - a) • (y - vertex v) := by
      module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  · simp only [objective]
    split_ifs with h
    · subst h
      simp
    · have hcoord : ∀ i, ‖(vertex w - vertex v) i‖ ≤ 2 := by
        intro i
        simp only [Pi.sub_apply, vertex]
        split_ifs <;> norm_num
      apply le_antisymm
      · exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr hcoord
      · obtain ⟨i, hi⟩ : ∃ i, w i ≠ v i := by
          by_contra hc
          push Not at hc
          exact h (funext hc)
        have h2 : ‖(vertex w - vertex v) i‖ = 2 := by
          simp only [Pi.sub_apply, vertex]
          cases hw : w i <;> cases hv : v i <;> simp_all <;> norm_num
        rw [← h2]
        exact norm_le_pi_norm _ i
  · classical
    have key : ∀ (t : QueryTree (Fin n → Bool)) (v : Fin n → Bool), t.run v = v →
        v ∈ t.misses.1 ∨ v = t.misses.2 := by
      intro t
      induction t with
      | answer w =>
        intro v hv
        right
        simpa [QueryTree.run, QueryTree.misses] using hv.symm
      | query w hit miss _ ihm =>
        intro v hv
        by_cases hwv : w = v
        · left
          simp [QueryTree.misses, hwv]
        · simp only [QueryTree.run, if_neg hwv] at hv
          rcases ihm v hv with h | h
          · left
            simp [QueryTree.misses, h]
          · right
            simpa [QueryTree.misses] using h
    have hsub : (Finset.univ : Finset (Fin n → Bool)) ⊆ insert t.misses.2 t.misses.1.toFinset := by
      intro v _
      rcases key t v (ht v) with h | h
      · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr h)
      · exact h ▸ Finset.mem_insert_self _ _
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le t.misses.2 t.misses.1.toFinset
    have h3 := List.toFinset_card_le t.misses.1
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h1
    omega
