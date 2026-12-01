import OMAStatements.S_mo_416719
import Mathlib

open OMA.S_mo_416719 in
theorem OMA.solution : type_of% @OMA.S_mo_416719.main := by
  intro R _ q i j hij
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp [T, a, Fin.sum_univ_five] <;> ring
