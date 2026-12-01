import OMAStatements.S_mo_458204
import Mathlib

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_458204.main := by
  intro n hn x hx
  set M := univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ x with hM
  obtain ⟨k, _, hk⟩ := exists_mem_eq_sup' (⟨⟨0, hn⟩, mem_univ _⟩ : (univ : Finset (Fin n)).Nonempty) x
  rw [← hM] at hk
  have hle : ∀ i, x i ≤ M := fun i => le_sup' x (mem_univ i)
  set a1 := ∑ i, x i with ha1
  set a2 := ∑ i, x i ^ 2 with ha2
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set D1 := ∑ i, (M - x i) with hD1
  set D2 := ∑ i, (M - x i) ^ 2 with hD2
  have eD1 : D1 = n * M - a1 := by
    rw [hD1, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have eD2 : D2 = n * M ^ 2 - 2 * M * a1 + a2 := by
    have : ∀ i, (M - x i) ^ 2 = M ^ 2 - 2 * M * x i + x i ^ 2 := fun i => by ring
    rw [hD2, sum_congr rfl (fun i _ => this i), sum_add_distrib, sum_sub_distrib, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  have hD1nn : 0 ≤ D1 := sum_nonneg (fun i _ => by linarith [hle i])
  have hsq : D2 ≤ D1 ^ 2 := sum_sq_le_sq_sum_of_nonneg (fun i _ => by linarith [hle i])
  have hcs : D1 ^ 2 ≤ ((n : ℝ) - 1) * D2 := by
    have h0 : M - x k = 0 := by rw [hk]; ring
    have e1 : D1 = ∑ i ∈ univ.erase k, (M - x i) := by
      rw [hD1, ← add_sum_erase _ _ (mem_univ k), h0, zero_add]
    have e2 : D2 = ∑ i ∈ univ.erase k, (M - x i) ^ 2 := by
      rw [hD2, ← add_sum_erase _ _ (mem_univ k), h0]; ring
    have := sq_sum_le_card_mul_sum_sq (s := univ.erase k) (f := fun i => M - x i)
    rw [card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin] at this
    rw [e1, e2]
    have hc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [← hc]
    exact this
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hnR]; linarith
  · rw [hk]
    exact single_le_sum (f := x) (fun i _ => (hx i).le) (mem_univ k)
  · rw [le_div_iff₀ hnR]
    have h1 : n * M - a1 ≤ √(((n : ℝ) - 1) * (n * a2 - a1 ^ 2)) := by
      refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
      have key : n * a2 - a1 ^ 2 = n * D2 - D1 ^ 2 := by rw [eD1, eD2]; ring
      rw [key, ← eD1]
      have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      nlinarith
    linarith
  · rw [div_le_iff₀ hnR]
    have h1 : √((n * a2 - a1 ^ 2) / ((n : ℝ) - 1)) ≤ n * M - a1 := by
      rw [← eD1]
      calc √((n * a2 - a1 ^ 2) / ((n : ℝ) - 1)) ≤ √(D1 ^ 2) := by
            apply Real.sqrt_le_sqrt
            have key : n * a2 - a1 ^ 2 = n * D2 - D1 ^ 2 := by rw [eD1, eD2]; ring
            rw [key]
            rcases eq_or_lt_of_le (show (1 : ℝ) ≤ n by exact_mod_cast hn) with h | h
            · rw [← h, sub_self, div_zero]; positivity
            · rw [div_le_iff₀ (by linarith)]
              nlinarith
        _ = D1 := Real.sqrt_sq hD1nn
    linarith
