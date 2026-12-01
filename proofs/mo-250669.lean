import OMAStatements.S_mo_250669
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_250669.main := by
  refine ⟨1 / 2, 1 / 2, 0, 0, 1 / 3, 2 / 3, 0, 0, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg Prod.fst h
    norm_num at h1
  · intro t
    simp
    ring
  · intro t
    simp
    ring
