import OMAStatements.S_mo_140084
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_140084.main := by
  have key : ∀ x : ℝ, OMA.S_mo_140084.F x = ((Int.fract x : ℝ) : ℂ) := by
    intro x
    set t := Int.fract x with ht
    have h0 : 0 ≤ t := Int.fract_nonneg x
    have h1 : t < 1 := Int.fract_lt_one x
    have hx : x = (⌊x⌋ : ℝ) + t := (Int.floor_add_fract x).symm
    have hexp : -Complex.exp (-2 * Complex.I * Real.pi * x) =
        Complex.exp (((Real.pi - 2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
      have e1 : (-2 * Complex.I * Real.pi * x) =
          (-(⌊x⌋ : ℤ) : ℤ) * (2 * Real.pi * Complex.I) + (-2 * Real.pi * t : ℝ) * Complex.I := by
        have hxC : (x : ℂ) = ((⌊x⌋ : ℤ) : ℂ) + (t : ℂ) := by
          rw [ht]; exact_mod_cast (Int.floor_add_fract x).symm
        rw [hxC]; push_cast; ring
      have e2 : ((Real.pi - 2 * Real.pi * t : ℝ) : ℂ) * Complex.I =
          (Real.pi : ℂ) * Complex.I + (-2 * Real.pi * t : ℝ) * Complex.I := by
        push_cast; ring
      rw [e1, e2, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
        Complex.exp_pi_mul_I]
      ring
    unfold OMA.S_mo_140084.F
    rw [hexp, Complex.log_exp]
    · have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      nlinarith [Real.pi_pos]
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      nlinarith [Real.pi_pos]
  intro a b f
  simp_rw [key]
