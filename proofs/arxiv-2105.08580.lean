import OMAStatements.S_arxiv_2105_08580
import Mathlib

open OMA.S_arxiv_2105_08580 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2105_08580.main := by
  have h1 : H 3 ![[2], [1], [1, 1]] ![0, 1, 2] = {-2, -1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3} := by
    decide +kernel
  have h2 : H 2 ![[3, 1], [2, 1, 1]] ![0, 2] = {-2, 0, 0, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 5} := by
    decide +kernel
  rw [h1, h2]
  refine ⟨rfl, by decide, by decide, by decide, ?_, rfl, by decide, by decide⟩
  intro e he
  rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro x hx hd
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have := Int.le_of_dvd (by decide) ((dvd_abs _ _).mpr hd)
    norm_num at this
    omega
