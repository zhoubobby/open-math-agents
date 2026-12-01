import OMAStatements.S_mo_384849
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_384849.main := by
  intro n
  exact Nat.exists_infinite_primes n
