import OMAStatements.S_mo_143272
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_143272.main := by
  intro F _ a b
  refine ⟨?_, ?_⟩
  · rw [Matrix.charpoly_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add, map_mul]
    ring
  · simp only [discrim]
    ring
