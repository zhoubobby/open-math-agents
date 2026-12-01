import OMAStatements.S_oeis_a347263
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a347263.main) := by
  intro h
  have h2 := h.2 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by decide +kernel) (by intro j hj1 hj2; omega)
  omega
