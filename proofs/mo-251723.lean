import OMAStatements.S_mo_251723
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_251723.main := by
  intro K _ _ M hM hdet
  have e := fun i j => congrFun (congrFun hM i) j
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  have e11 := e 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at e00 e01 e10 e11
  rw [Matrix.det_fin_two] at hdet
  have htr : M 0 0 + M 1 1 = 0 := by
    by_contra hne
    have hb : M 0 1 = 0 := by
      have : M 0 1 * (M 0 0 + M 1 1) = 0 := by linear_combination e01
      exact (mul_eq_zero.mp this).resolve_right hne
    have hc : M 1 0 = 0 := by
      have : M 1 0 * (M 0 0 + M 1 1) = 0 := by linear_combination e10
      exact (mul_eq_zero.mp this).resolve_right hne
    have had : (M 0 0 - M 1 1) * (M 0 0 + M 1 1) = 0 := by
      linear_combination e00 - e11
    have hd : M 0 0 = M 1 1 := sub_eq_zero.mp ((mul_eq_zero.mp had).resolve_right hne)
    rw [hb, hc, hd] at hdet
    rw [hb, hc] at e00
    rw [hd] at e00
    have : (2 : K) = 0 := by linear_combination hdet - e00
    norm_num at this
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, htr, Matrix.det_fin_two, hdet]
    simp only [map_zero, zero_mul, sub_zero, map_neg, map_one]
    ring
  · rw [Matrix.det_fin_two]
    simp [Matrix.sub_apply, Matrix.one_apply]
    linear_combination hdet - htr
  · rw [Matrix.det_fin_two]
    simp [Matrix.add_apply, Matrix.one_apply]
    linear_combination hdet + htr
