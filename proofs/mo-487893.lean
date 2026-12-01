import OMAStatements.S_mo_487893
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_487893.main := by
  intro x hx
  dsimp only
  have h01 : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr (fun h => absurd (hx h) (by decide))
  have h02 : x 0 - x 2 ≠ 0 := sub_ne_zero.mpr (fun h => absurd (hx h) (by decide))
  have h12 : x 1 - x 2 ≠ 0 := sub_ne_zero.mpr (fun h => absurd (hx h) (by decide))
  have ha : ∀ γ : Fin 3 → ℕ, (Matrix.of fun i j : Fin 3 => x i ^ γ (Fin.rev j)).det =
      x 0 ^ γ 2 * x 1 ^ γ 1 * x 2 ^ γ 0 - x 0 ^ γ 2 * x 1 ^ γ 0 * x 2 ^ γ 1
      - x 0 ^ γ 1 * x 1 ^ γ 2 * x 2 ^ γ 0 + x 0 ^ γ 1 * x 1 ^ γ 0 * x 2 ^ γ 2
      + x 0 ^ γ 0 * x 1 ^ γ 2 * x 2 ^ γ 1 - x 0 ^ γ 0 * x 1 ^ γ 1 * x 2 ^ γ 2 := by
    intro γ
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply]
    have r0 : Fin.rev (0 : Fin 3) = 2 := rfl
    have r1 : Fin.rev (1 : Fin 3) = 1 := rfl
    have r2 : Fin.rev (2 : Fin 3) = 0 := rfl
    rw [r0, r1, r2]
  set D := (Matrix.of fun i j : Fin 3 => x i ^ (![2, 1, 0] : Fin 3 → ℕ) (Fin.rev j)).det
    with hDdef
  have hD : D ≠ 0 := by
    rw [hDdef, ha]
    simp only [Matrix.cons_val]
    have := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h01 h02) h12)
    convert this using 1
    ring
  have z1 : (Matrix.of fun i j : Fin 3 => x i ^ (![1, 2, 0] + ![2, 1, 0] : Fin 3 → ℕ) (Fin.rev j)).det / D = 0 := by
    rw [div_eq_zero_iff]; left; rw [ha]
    simp only [Pi.add_apply, Matrix.cons_val, Nat.reduceAdd]
    ring
  have z2 : (Matrix.of fun i j : Fin 3 => x i ^ (![2, 0, 1] + ![2, 1, 0] : Fin 3 → ℕ) (Fin.rev j)).det / D = 0 := by
    rw [div_eq_zero_iff]; left; rw [ha]
    simp only [Pi.add_apply, Matrix.cons_val, Nat.reduceAdd]
    ring
  have z3 : (Matrix.of fun i j : Fin 3 => x i ^ (![0, 1, 2] + ![2, 1, 0] : Fin 3 → ℕ) (Fin.rev j)).det / D = 0 := by
    rw [div_eq_zero_iff]; left; rw [ha]
    simp only [Pi.add_apply, Matrix.cons_val, Nat.reduceAdd]
    ring
  have n1 : (Matrix.of fun i j : Fin 3 => x i ^ (![1, 0, 2] + ![2, 1, 0] : Fin 3 → ℕ) (Fin.rev j)).det / D
      = -((Matrix.of fun i j : Fin 3 => x i ^ (![1, 1, 1] + ![2, 1, 0] : Fin 3 → ℕ) (Fin.rev j)).det / D) := by
    rw [← neg_div]; congr 1; rw [ha, ha]
    simp only [Pi.add_apply, Matrix.cons_val, Nat.reduceAdd]
    ring
  have n2 : (Matrix.of fun i j : Fin 3 => x i ^ (![0, 2, 1] + ![2, 1, 0] : Fin 3 → ℕ) (Fin.rev j)).det / D
      = -((Matrix.of fun i j : Fin 3 => x i ^ (![1, 1, 1] + ![2, 1, 0] : Fin 3 → ℕ) (Fin.rev j)).det / D) := by
    rw [← neg_div]; congr 1; rw [ha, ha]
    simp only [Pi.add_apply, Matrix.cons_val, Nat.reduceAdd]
    ring
  have m7 : x 0 ^ 2 * x 1 + x 0 ^ 2 * x 2 + x 1 ^ 2 * x 0 + x 1 ^ 2 * x 2 + x 2 ^ 2 * x 0
      + x 2 ^ 2 * x 1
      = (Matrix.of fun i j : Fin 3 => x i ^ (![2, 1, 0] + ![2, 1, 0] : Fin 3 → ℕ) (Fin.rev j)).det / D
        - 2 * ((Matrix.of fun i j : Fin 3 => x i ^ (![1, 1, 1] + ![2, 1, 0] : Fin 3 → ℕ) (Fin.rev j)).det / D) := by
    rw [eq_sub_iff_add_eq, mul_div_assoc', eq_div_iff hD, add_mul, div_mul_cancel₀ _ hD, hDdef, ha, ha, ha]
    simp only [Pi.add_apply, Matrix.cons_val, Nat.reduceAdd]
    ring
  refine ⟨z1, z2, z3, n1, n2, ?_, m7⟩
  rw [z1, z2, z3, n1, n2, m7]
  ring
