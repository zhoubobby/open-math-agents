import OMAStatements.S_mo_225648
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_225648.main := by
  refine ⟨![![1, 0, 0], ![0, 1/2, 1/2]], ![1/2, 1/2, 0], ?_, ?_, ?_, ?_⟩
  · intro x
    fin_cases x <;>
      refine ⟨fun i => by fin_cases i <;> norm_num, ?_⟩ <;> simp [Fin.sum_univ_three] <;> norm_num
  · refine ⟨fun i => by fin_cases i <;> norm_num, ?_⟩
    simp [Fin.sum_univ_three]; norm_num
  · intro E
    fin_cases E <;> refine ⟨?_, ?_⟩ <;>
      first
      | (refine ⟨0, ?_⟩; simp [Finset.sum_insert]; norm_num; done)
      | (refine ⟨1, ?_⟩; simp [Finset.sum_insert]; norm_num; done)
      | (refine ⟨0, ?_⟩; simp [Finset.sum_insert]; done)
      | (refine ⟨1, ?_⟩; simp [Finset.sum_insert]; done)
  · rintro ⟨μ, ⟨_, hsum⟩, h⟩
    have h0 := h 0
    have h2 := h 2
    simp [Fin.sum_univ_two] at h0 h2 hsum
    linarith
