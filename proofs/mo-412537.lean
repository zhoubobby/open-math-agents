import OMAStatements.S_mo_412537
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_412537.main := by
  -- reflection-free half turn about the axis u
  have rot : ∀ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 ≠ 0 →
      (!![2 * a ^ 2 / (a ^ 2 + b ^ 2 + c ^ 2) - 1, 2 * a * b / (a ^ 2 + b ^ 2 + c ^ 2),
          2 * a * c / (a ^ 2 + b ^ 2 + c ^ 2);
        2 * a * b / (a ^ 2 + b ^ 2 + c ^ 2), 2 * b ^ 2 / (a ^ 2 + b ^ 2 + c ^ 2) - 1,
          2 * b * c / (a ^ 2 + b ^ 2 + c ^ 2);
        2 * a * c / (a ^ 2 + b ^ 2 + c ^ 2), 2 * b * c / (a ^ 2 + b ^ 2 + c ^ 2),
          2 * c ^ 2 / (a ^ 2 + b ^ 2 + c ^ 2) - 1] : Matrix (Fin 3) (Fin 3) ℝ) ∈
        Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    intro a b c hs
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply] <;> field_simp <;> ring
    · rw [Matrix.det_fin_three]
      simp
      field_simp
      ring
  have flip : ∀ y : Fin 3 → ℝ, ∃ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, R.mulVec y = -y := by
    intro y
    by_cases h01 : y 0 = 0 ∧ y 1 = 0
    · refine ⟨_, rot 1 0 0 (by norm_num), ?_⟩
      funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h01.1, h01.2]
    · have hs : (-(y 1)) ^ 2 + (y 0) ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by
        intro h
        apply h01
        constructor <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
      refine ⟨_, rot (-(y 1)) (y 0) 0 hs, ?_⟩
      have hs' : (y 1) ^ 2 + (y 0) ^ 2 ≠ 0 := by simpa using hs
      funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        field_simp <;> ring
  intro S hS A hA x hx
  have hA' := hA
  rw [Matrix.mem_orthogonalGroup_iff] at hA'
  have hdet : A.det = 1 ∨ A.det = -1 := by
    have h := congrArg Matrix.det hA'
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    have : (A.det - 1) * (A.det + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · left; linarith
    · right; linarith
  rcases hdet with h1 | h1
  · exact hS A (Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hA, h1⟩) x hx
  · have hB : -A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
      rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
      refine ⟨?_, ?_⟩
      · first
        | (rw [Matrix.transpose_neg, neg_mul_neg]; exact hA')
        | (rw [star_neg, neg_mul_neg]; exact hA')
      · rw [Matrix.det_neg, h1]; norm_num
    have hy := hS (-A) hB x hx
    obtain ⟨R, hR, hRy⟩ := flip ((-A).mulVec x)
    have := hS R hR _ hy
    rw [hRy, Matrix.neg_mulVec, neg_neg] at this
    exact this
