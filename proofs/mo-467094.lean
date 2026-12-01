import OMAStatements.S_mo_467094
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_467094.main := by
  intro G _ _ _
  constructor
  · intro hs g hg
    let N := Subgroup.normalClosure ({g} : Set G)
    have hcl : Subgroup.closure {x : G | IsConj g x} = N := by
      show Subgroup.closure {x : G | IsConj g x} = Subgroup.closure (Group.conjugatesOfSet {g})
      congr 1
      ext x
      simp [Group.mem_conjugatesOfSet_iff]
    rw [hcl]
    rcases hs.eq_bot_or_eq_top_of_normal N Subgroup.normalClosure_normal with h | h
    · exfalso
      have : g ∈ N := Subgroup.subset_normalClosure (Set.mem_singleton g)
      rw [h, Subgroup.mem_bot] at this
      exact hg this
    · exact h
  · intro h
    refine ⟨fun N hN => ?_⟩
    by_cases hb : N = ⊥
    · exact Or.inl hb
    right
    obtain ⟨⟨g, hgN⟩, hg1'⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hb
    have hg1 : g ≠ 1 := fun h => hg1' (Subtype.ext h)
    rw [eq_top_iff, ← h g hg1, Subgroup.closure_le]
    intro x hx
    obtain ⟨c, rfl⟩ := isConj_iff.mp hx
    exact hN.conj_mem g hgN c
