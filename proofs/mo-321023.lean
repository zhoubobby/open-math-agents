import OMAStatements.S_mo_321023
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321023.main) := by
  intro h
  have h1 := (h (Equiv.Perm (Fin 3)) 6 (by norm_num) (Equiv.swap 0 1)).mp (by decide +kernel)
  have h2 := Subgroup.mem_center_iff.mp h1.1 (Equiv.swap 1 2)
  revert h2
  decide +kernel
