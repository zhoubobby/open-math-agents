import OMAStatements.S_mo_496974
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_496974.main := by
  intro A hA hsq
  have hdet : A.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp hA).2
  rw [Matrix.det_fin_two] at hdet
  have e : ∀ i j, (A * A) i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := fun i j => by rw [hsq]
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  have e11 := e 1 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at e00 e01 e10 e11
  set a := A 0 0
  set b := A 0 1
  set c := A 1 0
  set d := A 1 1
  have ha2 : a * (a + d) = 2 := by linear_combination e00 + hdet
  have hd2 : d * (a + d) = 2 := by linear_combination e11 + hdet
  have hs : a + d ≠ 0 := by
    intro h; rw [h, mul_zero] at ha2; norm_num at ha2
  have hb : b = 0 := by
    have : b * (a + d) = 0 := by linear_combination e01
    exact (mul_eq_zero.mp this).resolve_right hs
  have hc : c = 0 := by
    have : c * (a + d) = 0 := by linear_combination e10
    exact (mul_eq_zero.mp this).resolve_right hs
  have haa : a * a = 1 := by rw [hb] at e00; simpa using e00
  have had : a * d = 1 := by rw [hb, hc] at hdet; simpa using hdet
  have hda : d = a := by linear_combination a * had - d * haa
  have hpm : a = 1 ∨ a = -1 := by
    have : (a - 1) * (a + 1) = 0 := by linear_combination haa
    rcases mul_eq_zero.mp this with h | h
    · left; linear_combination h
    · right; linear_combination h
  have hA' : A = !![a, b; c, d] := Matrix.eta_fin_two A
  rw [hA', hb, hc, hda]
  rcases hpm with h1 | h1
  · left
    rw [h1]
    exact Matrix.one_fin_two.symm
  · right
    rw [h1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
