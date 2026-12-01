import OMAStatements.S_arxiv_1812_08384
import Mathlib

open OMA.S_arxiv_1812_08384

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_08384.main := by
  refine ⟨fun n hn => ?_, fun t r s ht => ?_⟩
  · have key : ∀ n : ℕ, 4 * (∑ i ∈ Finset.range (n + 1), (i + 2) / 2) =
        (n + 1) ^ 2 + (if n % 2 = 0 then 3 else 0) + 4 * ((n + 1) / 2) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        have e : (n + 1 + 1) ^ 2 = (n + 1) ^ 2 + 2 * n + 3 := by ring
        rw [e]
        split_ifs with h1 h2 h2 <;> omega
    have hle : (n + 1) / 2 ≤ ∑ i ∈ Finset.range (n + 1), (i + 2) / 2 := by
      have := key n
      split_ifs at this <;> nlinarith [sq_nonneg (n + 1)]
    have := key n
    rw [Nat.mul_sub, this]
    split_ifs <;> omega
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [j]; push_cast; ring
    · simp only [h]; push_cast; field_simp; ring
    · simp only [j]; push_cast; ring
    · simp only [h]; push_cast; ring
