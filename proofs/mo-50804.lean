import OMAStatements.S_mo_50804
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_50804.main := by
  intro p hp
  show ((p * (2 + p) ^ 3 / (1 + 2 * p) ^ 3) ^ 2 + (p ^ 3 * (2 + p) / (1 + 2 * p)) ^ 2 +
      6 * (p * (2 + p) ^ 3 / (1 + 2 * p) ^ 3) * (p ^ 3 * (2 + p) / (1 + 2 * p))) ^ 2 -
    16 * (p * (2 + p) ^ 3 / (1 + 2 * p) ^ 3) * (p ^ 3 * (2 + p) / (1 + 2 * p)) *
      (4 * (1 + (p * (2 + p) ^ 3 / (1 + 2 * p) ^ 3) * (p ^ 3 * (2 + p) / (1 + 2 * p))) -
        3 * ((p * (2 + p) ^ 3 / (1 + 2 * p) ^ 3) + (p ^ 3 * (2 + p) / (1 + 2 * p)))) ^ 2 = 0
  generalize hu : 1 + 2 * p = u at hp ⊢
  have hp' : p = (u - 1) / 2 := by linarith
  subst hp'
  field_simp
  ring
