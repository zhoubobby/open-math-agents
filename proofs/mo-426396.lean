import OMAStatements.S_mo_426396
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_426396.main := by
  intro n hn
  have hext : ∀ {m : ℕ} (p q : Nat.Partition m), p.parts = q.parts → p = q := by
    intro m p q h
    cases p; cases q; simp only at h; subst h; rfl
  have e : Nat.Partition (n - 1) ≃ {π : Nat.Partition n // 1 ∈ π.parts} :=
    { toFun := fun π => ⟨⟨1 ::ₘ π.parts, by
          intro i hi
          rcases Multiset.mem_cons.mp hi with h | h
          · omega
          · exact π.parts_pos h, by
          rw [Multiset.sum_cons, π.parts_sum]; omega⟩, Multiset.mem_cons_self _ _⟩
      invFun := fun π => ⟨π.1.parts.erase 1, fun hi => π.1.parts_pos (Multiset.mem_of_mem_erase hi),
          by
            have := Multiset.sum_erase π.2
            rw [π.1.parts_sum] at this
            omega⟩
      left_inv := by
        intro π
        apply hext
        simp
      right_inv := by
        intro π
        apply Subtype.ext
        apply hext
        exact Multiset.cons_erase π.2 }
  rw [Fintype.card_congr e]
  have := Fintype.card_subtype_compl (fun π : Nat.Partition n => 1 ∈ π.parts)
  have h2 := Fintype.card_subtype_le (fun π : Nat.Partition n => 1 ∈ π.parts)
  omega
