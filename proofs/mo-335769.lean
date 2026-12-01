import OMAStatements.S_mo_335769
import Mathlib

open Matrix Polynomial OMA.S_mo_335769 in
theorem OMA.solution : type_of% @OMA.S_mo_335769.main := by
  intro n m A D B hrel u hu
  classical
  have hq : rootMultiplicity u ((1 : ℝ[X]) - X ^ 2) = 1 := by
    have e : (1 : ℝ[X]) - X ^ 2 = (X - C 1) * (X - C (-1)) * C (-1) := by
      simp only [map_neg, map_one]; ring
    have h1 : (X - C (1 : ℝ)) * (X - C (-1)) ≠ 0 :=
      mul_ne_zero (X_sub_C_ne_zero 1) (X_sub_C_ne_zero (-1))
    have h2 : (X - C (1 : ℝ)) * (X - C (-1)) * C (-1) ≠ 0 :=
      mul_ne_zero h1 (by simp)
    rw [e, rootMultiplicity_mul h2, rootMultiplicity_mul h1, rootMultiplicity_X_sub_C,
      rootMultiplicity_X_sub_C, rootMultiplicity_C]
    rcases hu with rfl | rfl <;> norm_num
  have hq0 : (1 : ℝ[X]) - X ^ 2 ≠ 0 := by
    intro h0
    have := congrArg (eval 0) h0
    simp at this
  have hpow : ∀ k : ℕ, rootMultiplicity u (((1 : ℝ[X]) - X ^ 2) ^ k) = k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hq0) hq0), ih, hq]
  have hfull : full B ≠ 0 := by
    intro h0
    have := congrArg (eval 0) h0
    rw [full, ← coe_evalRingHom, RingHom.map_det] at this
    have hm : (RingHom.mapMatrix (evalRingHom (0 : ℝ)))
        ((1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ[X]) - (X : ℝ[X]) • B.map C) = 1 := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [hm, det_one] at this
    exact one_ne_zero (this.trans (map_zero _))
  have hred : reduced A D ≠ 0 := by
    intro h0
    have := congrArg (eval 0) h0
    rw [reduced, ← coe_evalRingHom, RingHom.map_det] at this
    have hm : (RingHom.mapMatrix (evalRingHom (0 : ℝ)))
        ((1 : Matrix (Fin n) (Fin n) ℝ[X]) - (X : ℝ[X]) • A.map C +
          (X : ℝ[X]) ^ 2 • (D.map C - 1)) = 1 := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [hm, det_one] at this
    exact one_ne_zero (this.trans (map_zero _))
  have := congrArg (rootMultiplicity u) hrel
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hq0) hfull),
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hq0) hred), hpow, hpow] at this
  exact this
