import OMAStatements.S_mo_489410
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_489410.main := by
  let E : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun i j => Matrix.single i j 1
  have h12 : E 0 1 * E 1 0 = E 0 0 := by simp [E, Matrix.single_mul_single_same]
  have h21 : E 1 0 * E 0 1 = E 1 1 := by simp [E, Matrix.single_mul_single_same]
  have h0011 : E 0 0 * E 1 1 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.single_apply]
  constructor
  · intro ψ h
    have hd0 : Matrix.diagonal ![(1 : ℂ), 0] = E 0 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E, Matrix.single_apply]
    have hd1 : Matrix.diagonal ![(0 : ℂ), 1] = E 1 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E, Matrix.single_apply]
    have a := h 1 0
    have b := h 0 1
    rw [hd0] at a
    rw [hd1] at b
    have : ψ (E 0 0) = ψ (E 1 1) := by
      rw [← h12, ← h21, map_mul, map_mul, mul_comm]
    rw [a, b] at this
    exact one_ne_zero this
  · intro π h
    have a := h 1
    have : π (E 0 0) = π (E 1 1) := by
      rw [← h12, ← h21, map_mul, map_mul, mul_comm]
    have hz : π (E 0 0) * π (E 1 1) = 0 := by rw [← map_mul, h0011, map_zero]
    rw [← this] at hz
    change π (Matrix.single 0 0 1) * π (Matrix.single 0 0 1) = 0 at hz
    rw [a, one_mul] at hz
    exact one_ne_zero hz
