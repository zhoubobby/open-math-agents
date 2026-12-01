import OMAStatements.S_mo_386903
import Mathlib

open OMA.S_mo_386903 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_386903.main := by
  have part1 : ∀ p : ℝ[X],
      ((∃ x : ℝ, MultipleZero (fun t => p.eval (Real.exp t)) x) ↔
        ∃ y : ℝ, 0 < y ∧ p.eval y = 0 ∧ p.derivative.eval y = 0) ∧
      ((∃ x : ℝ, 0 < x ∧ MultipleZero (fun t => p.eval (Real.log t)) x) ↔
        ∃ y : ℝ, p.eval y = 0 ∧ p.derivative.eval y = 0) := by
    intro p
    have hexp : ∀ x, deriv (fun t => p.eval (Real.exp t)) x = p.derivative.eval (Real.exp x) * Real.exp x :=
      fun x => ((p.hasDerivAt (Real.exp x)).comp x (Real.hasDerivAt_exp x)).deriv
    have hlog : ∀ x, 0 < x → deriv (fun t => p.eval (Real.log t)) x = p.derivative.eval (Real.log x) * x⁻¹ :=
      fun x hx => ((p.hasDerivAt (Real.log x)).comp x (Real.hasDerivAt_log hx.ne')).deriv
    constructor
    · constructor
      · rintro ⟨x, h1, h2⟩
        rw [hexp] at h2
        exact ⟨Real.exp x, Real.exp_pos x, h1, (mul_eq_zero.mp h2).resolve_right (Real.exp_pos x).ne'⟩
      · rintro ⟨y, hy, h1, h2⟩
        refine ⟨Real.log y, ?_, ?_⟩
        · simp only [Real.exp_log hy]
          exact h1
        · rw [hexp, Real.exp_log hy, h2, zero_mul]
    · constructor
      · rintro ⟨x, hx, h1, h2⟩
        rw [hlog x hx] at h2
        exact ⟨Real.log x, h1, (mul_eq_zero.mp h2).resolve_right (inv_ne_zero hx.ne')⟩
      · rintro ⟨y, h1, h2⟩
        refine ⟨Real.exp y, Real.exp_pos y, ?_, ?_⟩
        · simp only [Real.log_exp]
          exact h1
        · rw [hlog _ (Real.exp_pos y), Real.log_exp, h2, zero_mul]
  refine ⟨part1, fun a b c ha => ?_⟩
  set q : ℝ[X] := C a * X ^ 2 + C b * X + C c with hqdef
  have hev : ∀ y, q.eval y = a * y ^ 2 + b * y + c := by
    intro y
    simp [hqdef]
  have hdv : ∀ y, q.derivative.eval y = 2 * a * y + b := by
    intro y
    simp [hqdef, derivative_X_pow]
    ring
  have hq : ∀ y, (q.eval y = 0 ∧ q.derivative.eval y = 0) ↔
      (discrim a b c = 0 ∧ y = -b / (2 * a)) := by
    intro y
    rw [hev, hdv, discrim]
    have h2a : (2 * a) ≠ 0 := mul_ne_zero two_ne_zero ha
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by linear_combination (2 * a * y + b) * h2 - 4 * a * h1, ?_⟩
      rw [eq_div_iff h2a]
      linarith
    · rintro ⟨h1, rfl⟩
      have h3 : 2 * a * (-b / (2 * a)) + b = 0 := by
        field_simp
        ring
      refine ⟨?_, h3⟩
      have h4 : 4 * a * (a * (-b / (2 * a)) ^ 2 + b * (-b / (2 * a)) + c) = 0 := by
        linear_combination (2 * a * (-b / (2 * a)) + b) * h3 - h1
      rcases mul_eq_zero.mp h4 with h5 | h5
      · exact absurd h5 (by positivity)
      · exact h5
  have fe : (fun t => a * Real.exp t ^ 2 + b * Real.exp t + c) = fun t => q.eval (Real.exp t) := by
    funext t
    rw [hev]
  have fl : (fun t => a * Real.log t ^ 2 + b * Real.log t + c) = fun t => q.eval (Real.log t) := by
    funext t
    rw [hev]
  rw [fe, fl, (part1 q).1, (part1 q).2]
  constructor
  · constructor
    · rintro ⟨y, hy, h1, h2⟩
      obtain ⟨hd, rfl⟩ := (hq y).mp ⟨h1, h2⟩
      exact ⟨hd, hy⟩
    · rintro ⟨hd, hy⟩
      exact ⟨-b / (2 * a), hy, (hq _).mpr ⟨hd, rfl⟩⟩
  · constructor
    · rintro ⟨y, h1, h2⟩
      exact ((hq y).mp ⟨h1, h2⟩).1
    · intro hd
      exact ⟨-b / (2 * a), (hq _).mpr ⟨hd, rfl⟩⟩
