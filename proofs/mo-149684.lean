import OMAStatements.S_mo_149684
import Mathlib

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_149684.main := by
  intro α M
  have L : ∀ (N : Matroid α) (C : Set α), (N.IsCircuit C ∧ N.Spanning C) ↔
      (C.Nonempty ∧ C ⊆ N.E ∧ ∀ e ∈ C, N.IsBase (C \ {e})) := by
    intro N C
    constructor
    · rintro ⟨hC, hS⟩
      refine ⟨hC.nonempty, hC.subset_ground, fun e he => ?_⟩
      rw [Matroid.isBase_iff_indep_closure_eq]
      exact ⟨hC.ssubset_indep (Set.sdiff_singleton_ssubset.mpr he),
        (hC.closure_sdiff_singleton_eq e).trans hS.closure_eq⟩
    · rintro ⟨⟨e, he⟩, hCE, hB⟩
      have hS : N.Spanning C := (hB e he).spanning_of_superset sdiff_subset hCE
      refine ⟨?_, hS⟩
      rw [Matroid.isCircuit_iff_forall_ssubset]
      refine ⟨(hB e he).dep_of_ssubset (Set.sdiff_singleton_ssubset.mpr he) hCE, ?_⟩
      intro I hI
      obtain ⟨f, hfC, hfI⟩ := Set.exists_of_ssubset hI
      exact (hB f hfC).indep.subset (Set.subset_sdiff_singleton hI.subset hfI)
  constructor
  · rintro ⟨C, h1, h2, h3, h4⟩
    obtain ⟨hne, hCE, hB⟩ := (L M C).mp ⟨h1, h2⟩
    obtain ⟨-, -, hB'⟩ := (L M✶ C).mp ⟨h3, h4⟩
    refine ⟨C, hne, hCE, fun e he => ⟨hB e he, ?_⟩⟩
    have := (Matroid.dual_isBase_iff' (M := M)).mp (hB' e he)
    have hset : M.E \ (C \ {e}) = insert e (M.E \ C) := by
      ext x
      simp only [mem_sdiff, mem_singleton_iff, mem_insert_iff]
      constructor
      · rintro ⟨hx, hn⟩
        by_cases hxe : x = e
        · exact Or.inl hxe
        · exact Or.inr ⟨hx, fun hc => hn ⟨hc, hxe⟩⟩
      · rintro (rfl | ⟨hx, hn⟩)
        · exact ⟨hCE he, fun h => h.2 rfl⟩
        · exact ⟨hx, fun h => hn h.1⟩
    rw [← hset]
    exact this.1
  · rintro ⟨C, hne, hCE, hB⟩
    obtain ⟨h1, h2⟩ := (L M C).mpr ⟨hne, hCE, fun e he => (hB e he).1⟩
    have hdual : ∀ e ∈ C, M✶.IsBase (C \ {e}) := by
      intro e he
      rw [Matroid.dual_isBase_iff']
      refine ⟨?_, sdiff_subset.trans hCE⟩
      have hset : M.E \ (C \ {e}) = insert e (M.E \ C) := by
        ext x
        simp only [mem_sdiff, mem_singleton_iff, mem_insert_iff]
        constructor
        · rintro ⟨hx, hn⟩
          by_cases hxe : x = e
          · exact Or.inl hxe
          · exact Or.inr ⟨hx, fun hc => hn ⟨hc, hxe⟩⟩
        · rintro (rfl | ⟨hx, hn⟩)
          · exact ⟨hCE he, fun h => h.2 rfl⟩
          · exact ⟨hx, fun h => hn h.1⟩
      rw [hset]
      exact (hB e he).2
    have hB2 : ∀ e ∈ C, M✶.IsBase (C \ {e}) := by
      intro e he
      exact hdual e he
    obtain ⟨h3, h4⟩ := (L M✶ C).mpr ⟨hne, hCE, hB2⟩
    exact ⟨C, h1, h2, h3, h4⟩
