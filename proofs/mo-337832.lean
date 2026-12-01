import OMAStatements.S_mo_337832
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_337832.main := by
  intro R _ S _ J a
  classical
  have key : ∀ T : Finset S, (∀ k ∈ T, ∃ b : R, a * b - 1 ∈ J k ∧ b * a - 1 ∈ J k) →
      ∃ b : R, ∀ k ∈ T, a * b - 1 ∈ J k ∧ b * a - 1 ∈ J k := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; exact ⟨0, by simp⟩
    | insert j T hj ih =>
      intro h
      obtain ⟨b1, hb1⟩ := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
      obtain ⟨b2, hb2r, hb2l⟩ := h j (Finset.mem_insert_self j T)
      set r := b1 + b2 - b1 * a * b2 with hrdef
      set l := b1 + b2 - b2 * a * b1 with hldef
      have hr : ∀ k ∈ insert j T, a * r - 1 ∈ J k := by
        intro k hk
        have e : a * r - 1 = -((a * b1 - 1) * (a * b2 - 1)) := by rw [hrdef]; noncomm_ring
        rw [e]
        apply neg_mem
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact TwoSidedIdeal.mul_mem_left _ _ _ hb2r
        · exact TwoSidedIdeal.mul_mem_right _ _ _ (hb1 k hk).1
      have hl : ∀ k ∈ insert j T, l * a - 1 ∈ J k := by
        intro k hk
        have e : l * a - 1 = -((b2 * a - 1) * (b1 * a - 1)) := by rw [hldef]; noncomm_ring
        rw [e]
        apply neg_mem
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact TwoSidedIdeal.mul_mem_right _ _ _ hb2l
        · exact TwoSidedIdeal.mul_mem_left _ _ _ (hb1 k hk).2
      refine ⟨r, fun k hk => ⟨hr k hk, ?_⟩⟩
      have e : r * a - 1 = (l * a - 1) + (l * (a * r - 1) - (l * a - 1) * r) * a := by
        noncomm_ring
      rw [e]
      refine add_mem (hl k hk) (TwoSidedIdeal.mul_mem_right _ _ _ (sub_mem ?_ ?_))
      · exact TwoSidedIdeal.mul_mem_left _ _ _ (hr k hk)
      · exact TwoSidedIdeal.mul_mem_right _ _ _ (hl k hk)
  constructor
  · rintro ⟨b, hb⟩ k
    exact ⟨b, hb k⟩
  · intro h
    have : Fintype S := Fintype.ofFinite S
    obtain ⟨b, hb⟩ := key Finset.univ (fun k _ => h k)
    exact ⟨b, fun k => hb k (Finset.mem_univ k)⟩
