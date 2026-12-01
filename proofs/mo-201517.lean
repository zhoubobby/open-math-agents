import OMAStatements.S_mo_201517
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_201517.main := by
  intro K _ _ f t s h0 hrec
  have I1 : Finset.Icc 1 1 = {1} := by decide
  have I2 : Finset.Icc 1 2 = {1, 2} := by decide
  have I3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have I4 : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  have s1 := hrec 1 (by norm_num)
  have s2 := hrec 2 (by norm_num)
  have s3 := hrec 3 (by norm_num)
  have s4 := hrec 4 (by norm_num)
  rw [I1] at s1
  rw [I2] at s2
  rw [I3] at s3
  rw [I4] at s4
  simp [Finset.sum_insert, h0] at s1 s2 s3 s4
  rw [s4, s3, s2, s1]
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.det_fin_three]
  simp [Matrix.submatrix, Fin.succAbove, Fin.lt_def]
  ring
