import OMAStatements.S_mo_38221
import Mathlib

open OMA.S_mo_38221 in
theorem OMA.solution : type_of% @OMA.S_mo_38221.main := by
  intro n p r
  classical
  have part1 : boundary n (ball n p) r = ball n (p + r) \ ball n p := by
    ext x
    simp only [boundary, ball, OMA.S_mo_38221.dist, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff]
    constructor
    · rintro ⟨h1, y, hy, hxy⟩
      refine ⟨?_, fun hx => ?_⟩
      · have hsub : x ⊆ y ∪ symmDiff x y := by
          intro a ha
          by_cases hay : a ∈ y
          · exact Finset.mem_union_left _ hay
          · exact Finset.mem_union_right _ (Finset.mem_symmDiff.mpr (Or.inl ⟨ha, hay⟩))
        have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        omega
      · have := h1 x hx
        simp at this
    · rintro ⟨h1, h2⟩
      refine ⟨fun y hy => ?_, ?_⟩
      · rw [Finset.card_pos, Finset.nonempty_iff_ne_empty, Ne, ← Finset.bot_eq_empty,
          symmDiff_eq_bot]
        rintro rfl; exact h2 hy
      · obtain ⟨y, hyx, hy⟩ := Finset.exists_subset_card_eq (show p ≤ x.card by omega)
        refine ⟨y, by omega, ?_⟩
        rw [symmDiff_comm, symmDiff_of_le hyx, Finset.card_sdiff_of_subset hyx]
        omega
  refine ⟨part1, ?_⟩
  rw [part1]
  have hset : ball n (p + r) \ ball n p =
      (Finset.univ : Finset (Finset (Fin n))).filter (fun x => p < x.card ∧ x.card ≤ p + r) := by
    ext x; simp only [ball, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hset, Finset.card_eq_sum_card_fiberwise (f := fun S : Finset (Fin n) => S.card)
    (t := Finset.Ioc p (p + r))]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_Ioc] at hi
    have hfib : ((Finset.univ : Finset (Finset (Fin n))).filter
        (fun x => p < x.card ∧ x.card ≤ p + r)).filter (fun S => S.card = i) =
        Finset.powersetCard i Finset.univ := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      omega
    rw [hfib, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro S hS
    have := (Finset.mem_filter.mp hS).2
    show S.card ∈ (Finset.Ioc p (p + r) : Set ℕ)
    rw [Finset.coe_Ioc, Set.mem_Ioc]; omega
