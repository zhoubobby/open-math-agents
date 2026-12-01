import OMAStatements.S_mo_307940
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_307940.main := by
  intro a b c ha hb hc
  nlinarith [mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (a - c)),
    mul_nonneg hc (sq_nonneg (a - b)), mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (a - b)),
    mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (b - c)),
    mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (a - c)),
    mul_nonneg (mul_nonneg ha hb) hc]
