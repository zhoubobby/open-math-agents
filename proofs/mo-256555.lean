import OMAStatements.S_mo_256555
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_256555.main) := by
  intro h
  have h1 := h (1 / 4) (by norm_num) (by norm_num) 1 {0} ∅
  rw [if_neg (by decide)] at h1
  unfold OMA.S_mo_256555.inner OMA.S_mo_256555.parity at h1
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp] at h1
  simp [Fintype.sum_bool, Finset.filter_singleton] at h1
  norm_num at h1
