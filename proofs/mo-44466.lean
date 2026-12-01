import OMAStatements.S_mo_44466
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_44466.main := by
  exact Nat.exists_prime_lt_and_le_two_mul _ (pow_ne_zero _ (by norm_num))
