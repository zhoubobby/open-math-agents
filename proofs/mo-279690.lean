import OMAStatements.S_mo_279690
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_279690.main := by
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, by norm_num, fun _ _ => false, ?_⟩
    rw [Fintype.card_eq_zero_iff]
    constructor
    rintro ⟨σ, hσ⟩
    simpa using hσ 0
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  refine ⟨m + 1, by omega, fun i j => decide (i = j ∨ i = 0 ∨ j = 0), ?_⟩
  let S := {σ : Equiv.Perm (Fin (m + 1)) // ∀ i, decide (i = σ i ∨ i = 0 ∨ σ i = 0) = true}
  have key : ∀ σ : S, σ.1 = Equiv.swap 0 (σ.1 0) := by
    rintro ⟨σ, hσ⟩
    simp only [decide_eq_true_eq] at hσ
    have hfix : ∀ i, i ≠ 0 → i ≠ σ 0 → σ i = i := by
      intro i hi0 hij
      rcases hσ i with h | h | h
      · exact h.symm
      · exact absurd h hi0
      · exfalso
        by_cases hj : σ 0 = 0
        · exact hi0 (σ.injective (h.trans hj.symm))
        · rcases hσ (σ 0) with h' | h' | h'
          · have := σ.injective h'
            exact hj this.symm
          · exact hj h'
          · exact hij (σ.injective (h.trans h'.symm))
    refine Equiv.ext fun i => ?_
    show σ i = Equiv.swap 0 (σ 0) i
    by_cases hi0 : i = 0
    · subst hi0; simp
    by_cases hij : i = σ 0
    · subst hij
      rw [Equiv.swap_apply_right]
      rcases hσ (σ 0) with h' | h' | h'
      · exact absurd (σ.injective h'.symm) hi0
      · exact absurd h' hi0
      · exact h'
    · rw [Equiv.swap_apply_of_ne_of_ne hi0 hij]
      exact hfix i hi0 hij
  let e : S ≃ Fin (m + 1) :=
    { toFun := fun σ => σ.1 0
      invFun := fun j => ⟨Equiv.swap 0 j, by
        intro i
        simp only [decide_eq_true_eq]
        by_cases hi : i = 0
        · right; left; exact hi
        by_cases hj : i = j
        · subst hj; right; right; simp
        · left; rw [Equiv.swap_apply_of_ne_of_ne hi hj]⟩
      left_inv := fun σ => Subtype.ext (key σ).symm
      right_inv := fun j => by simp }
  rw [Fintype.card_congr e, Fintype.card_fin]
