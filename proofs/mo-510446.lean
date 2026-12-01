import OMAStatements.S_mo_510446
import Mathlib

open OMA.S_mo_510446 in
theorem OMA.solution : type_of% @OMA.S_mo_510446.main := by
  intro U hU
  rw [Matrix.mem_unitaryGroup_iff] at hU
  have R : ∀ i j : Fin 3, U i 0 * star (U j 0) + U i 1 * star (U j 1) + U i 2 * star (U j 2) =
      if i = j then 1 else 0 := by
    intro i j
    have := congrFun (congrFun hU i) j
    simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three, Matrix.one_apply] at this
    simpa [Complex.star_def] using this
  have r00 := R 0 0
  have r01 := R 0 1
  have r10 := R 1 0
  have r11 := R 1 1
  simp only [if_true, show (0 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide,
    if_false] at r00 r01 r10 r11
  simp only [Complex.star_def] at r00 r01 r10 r11
  have hS : ∀ v : Fin 2 → ℂ, (starRingEnd ℂ) (U 0 2) * v 0 + (starRingEnd ℂ) (U 1 2) * v 1 = 0 →
      (trunc U * (trunc U).conjTranspose).mulVec v = v := by
    intro v hv
    funext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, trunc]
      linear_combination v 0 * r00 + v 1 * r01 - U 0 2 * hv
    · simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, trunc]
      linear_combination v 0 * r10 + v 1 * r11 - U 1 2 * hv
  by_cases hw : U 0 2 = 0 ∧ U 1 2 = 0
  · refine ⟨![1, 0], by simp, hS _ ?_⟩
    simp [hw.1, hw.2]
  · refine ⟨![-((starRingEnd ℂ) (U 1 2)), (starRingEnd ℂ) (U 0 2)], ?_, hS _ ?_⟩
    · intro h
      apply hw
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp at h0 h1
      exact ⟨h1, h0⟩
    · simp; ring
