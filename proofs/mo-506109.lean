import OMAStatements.S_mo_506109
import Mathlib

open OMA.S_mo_506109

theorem OMA.solution : type_of% @OMA.S_mo_506109.main := by
  intro u hu hu1
  have hx : (0 : ℝ) < u ^ 2 := by positivity
  have hlu : Real.log u ≠ 0 := by
    intro h
    rcases Real.log_eq_zero.mp h with h | h | h
    · linarith
    · exact hu1 h
    · linarith
  have hlx : Real.log (u ^ 2) ≠ 0 := by
    rw [Real.log_pow]; push_cast; exact mul_ne_zero two_ne_zero hlu
  have hd : HasDerivAt P (-(1 / u ^ 2) / Real.log (u ^ 2) ^ 2) (u ^ 2) := by
    have h := (Real.hasDerivAt_log hx.ne').inv hlx
    have e : P = Real.log⁻¹ := by funext x; simp [P]
    rw [e, one_div]
    exact h
  rw [hd.deriv]
  simp only [P]
  rw [Real.log_pow]
  push_cast
  field_simp
