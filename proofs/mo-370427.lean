import OMAStatements.S_mo_370427
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_370427.main := by
  intro f
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_, hx⟩
    have h := Polynomial.sub_dvd_eval_sub x 0 f
    rw [hx, sub_zero, zero_sub, dvd_neg, ← Polynomial.coeff_zero_eq_eval_zero] at h
    exact h
  · rintro ⟨k, -, hk⟩
    exact ⟨k, hk⟩
