import OMAStatements.S_mo_365064
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_365064.main := by
  intro X Y _ _ adj w wY _ hw0 hwadj hrow hcol hwY
  classical
  let t : X → Finset Y := fun x => Finset.univ.filter (adj x ·)
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp (by
    intro s
    set N := s.biUnion t
    have h1 : ∀ x ∈ s, ∑ y, w x y = ∑ y ∈ N, w x y := by
      intro x hx
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro y _ hy
      apply hwadj
      intro ha
      apply hy
      exact Finset.mem_biUnion.mpr ⟨x, hx, by simp [t, ha]⟩
    have key : (s.card : ℝ) ≤ N.card := by
      calc (s.card : ℝ) = ∑ x ∈ s, ∑ y, w x y := by simp [hrow]
        _ = ∑ x ∈ s, ∑ y ∈ N, w x y := Finset.sum_congr rfl h1
        _ = ∑ y ∈ N, ∑ x ∈ s, w x y := Finset.sum_comm
        _ ≤ ∑ y ∈ N, ∑ x, w x y := by
            apply Finset.sum_le_sum
            intro y _
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun x _ _ => hw0 x y)
        _ = N.card * wY := by simp [hcol]
        _ ≤ N.card * 1 := by
            apply mul_le_mul_of_nonneg_left hwY; positivity
        _ = N.card := mul_one _
    exact_mod_cast key)
  exact ⟨f, hf, fun x => by have := hft x; simpa [t] using this⟩
