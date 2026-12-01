import OMAStatements.S_arxiv_2005_03128
import Mathlib

open Polynomial OMA.S_arxiv_2005_03128 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2005_03128.main := by
  intro a ℓ k
  have hstep : ∀ (c : ℤ) (n : ℕ), dM a (C c * X ^ n) = C (c * ((n : ℤ) + a)) * X ^ (n + 1) := by
    intro c n
    simp only [dM, d, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow]
    rcases n with _ | n
    · simp; ring
    · simp only [Nat.cast_add, Nat.cast_one, map_add, map_mul, map_natCast, map_one]
      rw [show n + 1 - 1 = n by omega]
      ring
  have hiter : ∀ k : ℕ, (dM a)^[k] (X ^ ℓ) =
      C ((descPochhammer ℤ k).eval ((ℓ : ℤ) + k + a - 1)) * X ^ (ℓ + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, hstep, descPochhammer_succ_left]
      simp only [eval_mul, eval_X, eval_comp, eval_sub, eval_one]
      rw [show (ℓ : ℤ) + ((k + 1 : ℕ) : ℤ) + a - 1 - 1 = (ℓ : ℤ) + k + a - 1 by push_cast; ring,
        show ℓ + (k + 1) = ℓ + k + 1 by ring]
      congr 2
      push_cast
      ring
  rw [hiter, eval_eq_smeval, Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]
