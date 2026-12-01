import OMAStatements.S_mo_422913
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_422913.main := by
  have rep : ∀ Z : Matrix (Fin 3) (Fin 3) ℝ, Z.transpose = -Z →
      Z = !![0, Z 0 1, Z 0 2; -Z 0 1, 0, Z 1 2; -Z 0 2, -Z 1 2, 0] := by
    intro Z hZ
    ext i j
    have h := fun i j => congrFun (congrFun hZ i) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    fin_cases i <;> fin_cases j <;> simp <;> linarith [h 0 0, h 1 1, h 2 2, h 0 1, h 1 0,
      h 0 2, h 2 0, h 1 2, h 2 1]
  intro X hX hX0 Y hY
  rw [rep X hX, rep Y hY] at *
  generalize X 0 1 = a, X 0 2 = b, X 1 2 = c at *
  generalize Y 0 1 = d, Y 0 2 = e, Y 1 2 = f at *
  constructor
  · intro h
    rw [Matrix.mul_fin_three, Matrix.mul_fin_three] at h
    have E := fun i j => congrFun (congrFun h i) j
    have m1 : a * e = b * d := by
      have hE := E 1 2
      simp at hE
      first | linear_combination hE | linear_combination (-1 : ℝ) * hE | nlinarith [hE]
    have m2 : a * f = c * d := by
      have hE := E 0 2
      simp at hE
      first | linear_combination hE | linear_combination (-1 : ℝ) * hE | nlinarith [hE]
    have m3 : b * f = c * e := by
      have hE := E 0 1
      simp at hE
      first | linear_combination hE | linear_combination (-1 : ℝ) * hE | nlinarith [hE]
    have hS : a ^ 2 + b ^ 2 + c ^ 2 ≠ 0 := by
      intro hS
      have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
      have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
      have hc : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
      apply hX0
      rw [ha, hb, hc]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    refine ⟨(a * d + b * e + c * f) / (a ^ 2 + b ^ 2 + c ^ 2), ?_⟩
    have hd : d = (a * d + b * e + c * f) / (a ^ 2 + b ^ 2 + c ^ 2) * a := by
      field_simp; linear_combination (-b) * m1 + (-c) * m2
    have he : e = (a * d + b * e + c * f) / (a ^ 2 + b ^ 2 + c ^ 2) * b := by
      field_simp; linear_combination a * m1 - c * m3
    have hf : f = (a * d + b * e + c * f) / (a ^ 2 + b ^ 2 + c ^ 2) * c := by
      field_simp; linear_combination a * m2 + b * m3
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith [hd, he, hf]
  · rintro ⟨k, hk⟩
    rw [hk, Matrix.smul_mul, Matrix.mul_smul]
