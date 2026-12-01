import OMAStatements.S_mo_304470
import Mathlib

open OMA.S_mo_304470 Topology

theorem OMA.solution : type_of% @OMA.S_mo_304470.main := by
  intro X _ hinf hanti hT2
  have hcof : ∀ U : Set X, IsOpen[orderTop X] U → U = ∅ ∨ Uᶜ.Finite := by
    intro U hU
    change TopologicalSpace.GenerateOpen _ U at hU
    induction hU with
    | basic s hs =>
      right
      rcases hs with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · apply (Set.finite_singleton x).subset
        intro y hy
        simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_not] at hy
        by_contra hne
        exact hanti x y (fun e => hne e.symm) hy
      · apply (Set.finite_singleton x).subset
        intro y hy
        simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_not] at hy
        by_contra hne
        exact hanti y x hne hy
    | univ => right; simp
    | inter s t _ _ hs ht =>
      rcases hs with hs | hs
      · left; rw [hs, Set.empty_inter]
      rcases ht with ht | ht
      · left; rw [ht, Set.inter_empty]
      right; rw [Set.compl_inter]; exact hs.union ht
    | sUnion S _ hS =>
      by_cases h : ∃ s ∈ S, s ≠ ∅
      · obtain ⟨s, hsS, hs⟩ := h
        right
        rcases hS s hsS with h1 | h1
        · exact absurd h1 hs
        · exact h1.subset (Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem hsS))
      · left
        push Not at h
        exact Set.sUnion_eq_empty.mpr h
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  obtain ⟨u, v, hu, hv, hau, hbv, huv⟩ := @t2_separation X (orderTop X) hT2 a b hab
  rcases hcof u hu with h1 | h1
  · rw [h1] at hau; exact hau
  rcases hcof v hv with h2 | h2
  · rw [h2] at hbv; exact hbv
  have : (Set.univ : Set X) ⊆ uᶜ ∪ vᶜ := by
    intro x _
    by_contra hx
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hx
    exact Set.disjoint_left.mp huv hx.1 hx.2
  exact Set.infinite_univ ((h1.union h2).subset this)
