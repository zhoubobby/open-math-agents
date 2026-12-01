import OMAStatements.S_arxiv_2109_08217
import Mathlib

open OMA.S_arxiv_2109_08217 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2109_08217.main := by
  intro F _ x hx hrec
  have hQ : ∀ n : ℤ, K (x n) (x (n + 1)) = K (x (n + 1)) (x (n + 2)) := by
    intro n
    have h0 := hx n
    have h1 := hx (n + 1)
    have h2 := hx (n + 2)
    have hr := hrec n
    simp only [K]
    field_simp
    linear_combination (x n - x (n + 2)) * hr
  have hP0 : ∀ n : ℤ, K (x n) (x (n + 1)) = K (x 0) (x 1) := by
    intro n
    induction n using Int.induction_on with
    | zero => rfl
    | succ k ih =>
      rw [← ih, hQ k]
      ring_nf
    | pred k ih =>
      rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring, ← ih]
      have := hQ (-(k : ℤ) - 1)
      rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring, show -(k : ℤ) - 1 + 2 = -(k : ℤ) + 1 by ring] at this
      exact this
  have hP : ∀ n : ℤ, K (x n) (x (n + 1)) = K (x 1) (x 2) := by
    intro n
    have h0 := hQ 0
    simp only [zero_add] at h0
    rw [hP0 n, h0]
    try norm_num
  refine ⟨hP, fun n => ?_⟩
  rw [← hP n]
  have h0 := hx n
  have h1 := hx (n + 1)
  have hr := hrec n
  simp only [K]
  field_simp
  first
    | linear_combination hr
    | linear_combination (-1 : F) * hr
    | linear_combination x (n + 1) * hr
    | linear_combination (-(x (n + 1))) * hr
    | linear_combination x n * hr
    | linear_combination (-(x n)) * hr
    | linear_combination x n * x (n + 1) * hr
    | linear_combination (-(x n * x (n + 1))) * hr
