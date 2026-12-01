import OMAStatements.S_oeis_a049828
import Mathlib

open OMA.S_oeis_a049828 in
theorem OMA.solution : type_of% @OMA.S_oeis_a049828.main := by
  intro n
  unfold eucl
  rcases n with _ | m
  · rfl
  · rw [euclAux, if_neg (Nat.succ_ne_zero m), Nat.mod_self, zero_add]
    rcases m with _ | k
    · rfl
    · rw [euclAux, if_pos rfl]
