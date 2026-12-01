import OMAStatements.S_mo_384150
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_384150.main := by
  intro f x x0 n hx hf hf2
  exact taylor_mean_remainder_lagrange hx hf hf2
