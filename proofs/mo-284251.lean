import OMAStatements.S_mo_284251
import Mathlib

open OMA.S_mo_284251

theorem OMA.solution : type_of% @OMA.S_mo_284251.main := by
  let P : Matrix (Fin 5) (Fin 5) ℚ :=
    !![1, 0, 0, 0, 0; (-1 : ℚ), 1, 0, 0, 0; (-1 : ℚ), 1, (-1 : ℚ), 0, 0;
       1, (-1 : ℚ), 0, 1, 0; 0, 0, 1, (-1 : ℚ), 1]
  let Q : Matrix (Fin 5) (Fin 5) ℚ :=
    !![1, (-1 : ℚ), 1, 1, (-1 : ℚ); 0, 1, (-1 : ℚ), (-1 : ℚ), 1; 0, 0, 1, 1, (-1 : ℚ);
       0, 0, 0, 1, (-1 : ℚ); 0, 0, 0, 0, 1]
  let d : Fin 5 → ℚ := ![1, 1, 1, 1, 0]
  have hPQ : P * A.submatrix Fin.succ Fin.castSucc * Q = Matrix.diagonal d := by
    decide +kernel
  have hP : P.det ≠ 0 := by
    rw [show P.det = -1 by decide +kernel]; norm_num
  have hQ : Q.det ≠ 0 := by
    rw [show Q.det = 1 by decide +kernel]; norm_num
  have h1 := Matrix.rank_mul_eq_left_of_det_ne_zero Q (P * A.submatrix Fin.succ Fin.castSucc) hQ
  have h2 := Matrix.rank_mul_eq_right_of_det_ne_zero P (A.submatrix Fin.succ Fin.castSucc) hP
  rw [← h2, ← h1, hPQ, Matrix.rank_diagonal]
  decide
