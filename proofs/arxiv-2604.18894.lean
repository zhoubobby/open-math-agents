import OMAStatements.S_arxiv_2604_18894
import Mathlib

open OMA.S_arxiv_2604_18894 Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_18894.main := by
  have hinv : ∀ x : ℝ, (A x)⁻¹ = !![1, -x; 0, 1] := by
    intro x
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have m1 : ∀ x : ℝ, (A x)⁻¹ * As1 * A x = !![0, -2 * x - 1; 0, 2] := by
    intro x
    rw [hinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, As1, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have m2 : ∀ x : ℝ, (A x)⁻¹ * As2 * A x = !![1 - x, 1 - x ^ 2; 1, 1 + x] := by
    intro x
    rw [hinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, As2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hf : ∀ x : ℝ, f x = 4 + 2 * x + 2 * x ^ 2 := by
    intro x
    simp [f, A, G, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hfeas : ∀ x : ℝ, Feasible x ↔ x ∈ Set.Icc (-1 : ℝ) (-1 / 2) := by
    intro x
    rw [Feasible, m1, m2, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      have a := h1 0 1
      have b := h2 1 1
      simp at a b
      constructor <;> linarith
    · rintro ⟨hx1, hx2⟩
      refine ⟨fun i j => ?_, fun i j => ?_⟩ <;> fin_cases i <;> fin_cases j <;> simp <;> first | nlinarith | (rw [abs_le]; constructor <;> linarith)
  refine ⟨fun x => ⟨m1 x, m2 x⟩, hfeas, hf, ⟨(hfeas _).mpr ⟨le_rfl, by norm_num⟩, fun x hx => ?_⟩,
    ⟨(hfeas _).mpr ⟨by norm_num, le_rfl⟩, fun x hx => ?_⟩, ⟨?_, ?_⟩, fun x => ?_⟩
  · rw [hfeas] at hx
    obtain ⟨h1, h2⟩ := hx
    rw [hf, hf]
    constructor
    · nlinarith
    · intro h
      nlinarith
  · rw [hfeas] at hx
    obtain ⟨h1, h2⟩ := hx
    rw [hf, hf]
    constructor
    · nlinarith [sq_nonneg (x + 1 / 2)]
    · intro h
      have : (x + 1 / 2) ^ 2 = 0 := by nlinarith
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      linarith
  · rw [m1]
    norm_num
  · rw [m2]
    norm_num
  · have e : (A x)ᵀ * G * A x = !![2, 2 * x + 1; 2 * x + 1, 2 * x ^ 2 + 2 * x + 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, G, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [e, Matrix.isDiag_iff_diagonal_diag]
    constructor
    · intro h
      have := congrFun (congrFun h 0) 1
      simp [Matrix.diagonal] at this
      linarith
    · intro h
      subst h
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal]
