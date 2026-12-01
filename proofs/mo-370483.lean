import OMAStatements.S_mo_370483
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_370483.main := by
  let A : RingCat.{0} := RingCat.of (Matrix (Fin 2) (Fin 2) ℤ)
  let f : ℤ × ℤ →+* A :=
    { toFun := fun z => (Matrix.diagonal ![z.1, z.2] : Matrix (Fin 2) (Fin 2) ℤ)
      map_one' := by
        show Matrix.diagonal ![(1 : ℤ), 1] = 1
        ext i j; fin_cases i <;> fin_cases j <;> simp
      map_mul' := by
        intro x y
        show Matrix.diagonal ![x.1 * y.1, x.2 * y.2] =
          Matrix.diagonal ![x.1, x.2] * Matrix.diagonal ![y.1, y.2]
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; funext i; fin_cases i <;> rfl
      map_zero' := by
        show Matrix.diagonal ![(0 : ℤ), 0] = 0
        ext i j; fin_cases i <;> fin_cases j <;> simp
      map_add' := by
        intro x y
        show Matrix.diagonal ![x.1 + y.1, x.2 + y.2] =
          Matrix.diagonal ![x.1, x.2] + Matrix.diagonal ![y.1, y.2]
        rw [Matrix.diagonal_add]
        congr 1; funext i; fin_cases i <;> rfl }
  refine ⟨A, f, ?_⟩
  rintro ⟨B, C, e, he⟩
  let x : A := f (1, 0)
  let y : A := (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ)
  have hx : e x = ((1 : B), (0 : C)) := by
    have := he (1, 0)
    simpa using this
  have hcomm : e (x * y) = e (y * x) := by
    rw [map_mul, map_mul, hx]
    ext <;> simp
  have hxy := e.injective hcomm
  have h1 : (x * y : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 1 := by
    show ((Matrix.diagonal ![(1 : ℤ), 0] * !![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ)) 0 1 = 1
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : (y * x : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := by
    show ((!![0, 1; 0, 0] * Matrix.diagonal ![(1 : ℤ), 0] : Matrix (Fin 2) (Fin 2) ℤ)) 0 1 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h3 : (x * y : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = (y * x : Matrix (Fin 2) (Fin 2) ℤ) 0 1 := by
    rw [show (x * y : Matrix (Fin 2) (Fin 2) ℤ) = (y * x : Matrix (Fin 2) (Fin 2) ℤ) from hxy]
  rw [h1, h2] at h3
  exact one_ne_zero h3
