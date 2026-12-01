import OMAStatements.S_mo_106899
import Mathlib

open OMA.S_mo_106899 in
theorem OMA.solution : type_of% @OMA.S_mo_106899.main := by
  intro R _ n A B
  refine ⟨⟨fun p q h => ?_, fun p => by simp [liftA]⟩, ⟨fun p q h => ?_, fun p => by simp [liftB]⟩, ?_⟩
  · simp only [liftA]
    rcases h with h | ⟨h1, h2⟩
    · rw [if_neg (fun e => by rw [e] at h; exact lt_irrefl _ h)]
      rw [if_neg]
      rintro ⟨e1, e2⟩
      rw [e1, e2] at h
      exact absurd h (by decide)
    · rw [if_pos h1, if_neg (fun e => by rw [e] at h2; exact lt_irrefl _ h2)]
  · simp only [liftB]
    rcases h with h | ⟨h1, h2⟩
    · rw [if_neg (fun e => by rw [e] at h; exact lt_irrefl _ h)]
      rw [if_neg]
      rintro ⟨e1, e2⟩
      rw [e1, e2] at h
      exact absurd h (by decide)
    · rw [if_pos h1, if_neg (fun e => by rw [e] at h2; exact lt_irrefl _ h2)]
  · ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three, liftA, liftB]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
