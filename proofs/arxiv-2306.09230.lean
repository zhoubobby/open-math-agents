import OMAStatements.S_arxiv_2306_09230
import Mathlib

open OMA.S_arxiv_2306_09230 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_09230.main := by
  have I3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have I4 : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  have I5 : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
  have I6 : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
  have hz : ∀ (h : ℚ) (k i : ℕ), 1 ≤ i → i ≤ k →
      ((((i : ℚ) - 1) * (1 - (-6 / h)) - 4) * (((i : ℚ) - 2) * (1 - (-6 / h)) - 5) *
        (((i : ℚ) - 2) * (1 - (-6 / h)) - 6)) = 0 → dimYstar h k = 0 := by
    intro h k i hi hik h0
    unfold dimYstar dimY
    rw [Finset.prod_eq_zero (i := i) (Finset.mem_Icc.mpr ⟨hi, hik⟩) (by rw [h0, zero_div]),
      mul_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [dimYstar, dimY, I5, Finset.prod_insert, Nat.factorial] <;> norm_num
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [dimYstar, dimY, I6, Finset.prod_insert, Nat.factorial] <;> norm_num
  · intro k hk
    refine ⟨hz 9 k 5 (by norm_num) (by omega) (by norm_num),
      hz 12 k 6 (by norm_num) (by omega) (by norm_num),
      hz 18 k 4 (by norm_num) (by omega) (by norm_num),
      hz 24 k 6 (by norm_num) (by omega) (by norm_num),
      hz 30 k 7 (by norm_num) (by omega) (by norm_num)⟩
  · simp [dimYstar, dimY, I3, Finset.prod_insert, Nat.factorial]; norm_num
  · simp [dimYstar, dimY, I4, Finset.prod_insert, Nat.factorial]; norm_num
