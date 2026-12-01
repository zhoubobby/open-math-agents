import OMAStatements.S_arxiv_1911_03190
import Mathlib

open Real Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_1911_03190.main := by
  intro N hN
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hrefl : ∀ k : ℕ, k ≤ N → sin (((N - k : ℕ) : ℝ) * π / N) = sin (π - k * π / N) := by
    intro k hk
    congr 1
    rw [Nat.cast_sub hk]
    field_simp
  refine ⟨?_, ?_⟩
  · apply Finset.sum_nbij' (fun p => p.1) (fun k => (k, N - k))
    · intro p hp
      simp only [mem_filter, mem_product, mem_Icc] at hp ⊢
      omega
    · intro k hk
      simp only [mem_filter, mem_product, mem_Icc] at hk ⊢
      omega
    · intro p hp
      simp only [mem_filter, mem_product, mem_Icc] at hp
      ext
      · rfl
      · simp only; omega
    · intro k hk; rfl
    · intro p hp
      simp only [mem_filter, mem_product, mem_Icc] at hp
      have h2 : p.2 = N - p.1 := by omega
      have hk : p.1 ≤ N := by omega
      rw [h2, hrefl p.1 hk, Nat.cast_sub hk]
  · have hS : ∀ k ∈ Icc 1 (N - 1), 1 / ((k : ℝ) * (N - k)) * sin (k * π / N) * sin (π - k * π / N) =
        1 / N * (1 / (k : ℝ) * sin (k * π / N) ^ 2) +
          1 / N * (1 / ((N - k : ℕ) : ℝ) * sin (((N - k : ℕ) : ℝ) * π / N) ^ 2) := by
      intro k hk
      rw [mem_Icc] at hk
      have hk' : k ≤ N := by omega
      rw [hrefl k hk', sin_pi_sub, Nat.cast_sub hk']
      have h1 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      have h2 : (N : ℝ) - k ≠ 0 := by
        rw [sub_ne_zero]; exact_mod_cast (show N ≠ k by omega)
      field_simp
      ring
    rw [sum_congr rfl hS, sum_add_distrib, ← mul_sum, ← mul_sum]
    have hswap : ∑ k ∈ Icc 1 (N - 1), 1 / ((N - k : ℕ) : ℝ) * sin (((N - k : ℕ) : ℝ) * π / N) ^ 2 =
        ∑ k ∈ Icc 1 (N - 1), 1 / (k : ℝ) * sin (k * π / N) ^ 2 := by
      apply Finset.sum_nbij' (fun k => N - k) (fun k => N - k)
      · intro k hk; simp only [mem_Icc] at hk ⊢; omega
      · intro k hk; simp only [mem_Icc] at hk ⊢; omega
      · intro k hk; simp only [mem_Icc] at hk; omega
      · intro k hk; simp only [mem_Icc] at hk; omega
      · intro k hk; rfl
    rw [hswap]
    have htop : ∑ k ∈ Icc 1 N, 1 / (k : ℝ) * sin (k * π / N) ^ 2 =
        ∑ k ∈ Icc 1 (N - 1), 1 / (k : ℝ) * sin (k * π / N) ^ 2 := by
      have e : N = (N - 1) + 1 := by omega
      conv_lhs => rw [e]
      rw [Finset.sum_Icc_succ_top (by omega), ← e]
      rw [show (N : ℝ) * π / N = π by field_simp, sin_pi]
      ring
    rw [htop]
    ring
