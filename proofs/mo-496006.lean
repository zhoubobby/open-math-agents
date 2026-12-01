import OMAStatements.S_mo_496006
import Mathlib

/-- At `n = 3`, `r = 1` the two determinants are `-5/3` and `-1`, so `g 3 1 = 5/3 > 1`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496006.main) := by
  intro h
  have h2 := (h 3 (by norm_num) (by decide)).2.1 1
  have hc : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [e, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [e, Real.sin_pi_sub, Real.sin_pi_div_three]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3' : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have key2 : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 :=
    fun M => Matrix.det_fin_two M
  have key1 : ∀ M : Matrix (Fin 1) (Fin 1) ℝ, M.det = M 0 0 := fun M => Matrix.det_fin_one M
  have e00 : OMA.S_mo_496006.cosineMatrix 3 1 (0 : Fin 2) (0 : Fin 2) = 1 / Real.sqrt 3 := by
    simp [OMA.S_mo_496006.cosineMatrix]
  have e01 : OMA.S_mo_496006.cosineMatrix 3 1 (0 : Fin 2) (1 : Fin 2) = 2 / Real.sqrt 3 := by
    simp [OMA.S_mo_496006.cosineMatrix]
  have e10 : OMA.S_mo_496006.cosineMatrix 3 1 (1 : Fin 2) (0 : Fin 2) = 2 / Real.sqrt 3 := by
    simp [OMA.S_mo_496006.cosineMatrix]
  have e11 : OMA.S_mo_496006.cosineMatrix 3 1 (1 : Fin 2) (1 : Fin 2) = 2 / Real.sqrt 3 * (-1 / 2) := by
    have e : OMA.S_mo_496006.cosineMatrix 3 1 (1 : Fin 2) (1 : Fin 2) =
        2 / Real.sqrt 3 * Real.cos (2 * Real.pi / 3) := by
      simp [OMA.S_mo_496006.cosineMatrix]
    rw [e, hc]
  have s00 : OMA.S_mo_496006.sineMatrix 3 1 (0 : Fin 1) (0 : Fin 1) =
      -(2 / Real.sqrt 3 * (Real.sqrt 3 / 2)) := by
    have e : OMA.S_mo_496006.sineMatrix 3 1 (0 : Fin 1) (0 : Fin 1) =
        -(2 / Real.sqrt 3 * Real.sin (2 * Real.pi / 3)) := by
      simp [OMA.S_mo_496006.sineMatrix]
      ring
    rw [e, hs]
  have hne : Real.sqrt 3 ≠ 0 := h3'.ne'
  have ht2 : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 1 / 3 := by
    rw [← mul_inv, h3]; norm_num
  have e1 : 2 / Real.sqrt 3 * (Real.sqrt 3 / 2) = 1 := by
    rw [div_mul_div_comm, mul_comm]
    exact div_self (mul_ne_zero hne two_ne_zero)
  have hg : OMA.S_mo_496006.g 3 1 = 5 / 3 := by
    unfold OMA.S_mo_496006.g
    rw [key2 (OMA.S_mo_496006.cosineMatrix 3 1), key1 (OMA.S_mo_496006.sineMatrix 3 1), e00, e01, e10, e11, s00, e1]
    simp only [div_eq_mul_inv]
    linear_combination (5 : ℝ) * ht2
  have h2' : |OMA.S_mo_496006.g 3 1| ≤ 1 := by exact_mod_cast h2
  rw [hg] at h2'
  norm_num [abs_le] at h2'
