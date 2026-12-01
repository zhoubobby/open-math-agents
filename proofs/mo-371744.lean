import OMAStatements.S_mo_371744
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_371744.main := by
  intro P _ _
  have hanti : ∀ L : LowerSet P, IsAntichain (· ≤ ·) {x | Maximal (· ∈ (L : Set P)) x} := by
    intro L x hx y hy hxy hle
    exact hxy (le_antisymm hle (hx.2 hy.1 hle))
  refine ⟨{ toFun := fun A => lowerClosure A.1
            invFun := fun L => ⟨{x | Maximal (· ∈ (L : Set P)) x}, hanti L⟩
            left_inv := ?_
            right_inv := ?_ }, fun A => rfl, fun A B => ?_⟩
  · rintro ⟨A, hA⟩
    apply Subtype.ext
    ext x
    exact hA.maximal_mem_lowerClosure_iff_mem
  · intro L
    apply SetLike.ext'
    apply le_antisymm
    · intro x hx
      obtain ⟨m, hm, hxm⟩ := hx
      exact L.lower hxm hm.1
    · intro x hx
      obtain ⟨m, hxm, hm⟩ := (Set.toFinite (L : Set P)).exists_le_maximal hx
      exact ⟨m, hm, hxm⟩
  · show lowerClosure A.1 ≤ lowerClosure B.1 ↔ _
    rw [lowerClosure_le]
    constructor
    · intro h x hx
      obtain ⟨y, hy, hxy⟩ := h hx
      exact ⟨y, hy, hxy⟩
    · intro h x hx
      obtain ⟨y, hy, hxy⟩ := h x hx
      exact ⟨y, hy, hxy⟩
