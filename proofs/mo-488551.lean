import OMAStatements.S_mo_488551
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_488551.main := by
  intro K _
  have hprod : ∀ a b c : K, !![1, a; 0, 1] * !![1, b; 0, 1] * !![1, 0; c, 1] =
      !![1 + (a + b) * c, a + b; c, 1] := by
    intro a b c
    simp only [Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one,
        Matrix.head_fin_const] <;> ring
  refine ⟨?_, by simp [Matrix.det_fin_two], fun a b c h => ?_⟩
  · ext g
    simp only [Set.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨a, b, c⟩, rfl⟩
      rw [hprod]
      refine ⟨?_, by simp⟩
      rw [Matrix.det_fin_two_of]; ring
    · rintro ⟨hdet, h11⟩
      refine ⟨⟨g 0 1, 0, g 1 0⟩, ?_⟩
      simp only
      rw [hprod]
      rw [Matrix.det_fin_two, h11] at hdet
      ext i j; fin_cases i <;> fin_cases j <;> simp [h11] <;> linear_combination -hdet
  · rw [hprod] at h
    have := congrFun (congrFun h 1) 1
    simp at this
