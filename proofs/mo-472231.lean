import OMAStatements.S_mo_472231
import Mathlib

open OMA.S_mo_472231

theorem OMA.solution : type_of% @OMA.S_mo_472231.main := by
  have hs : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  -- the Hadamard transform on length 4, entrywise
  have H4 : ∀ (F : ℕ → ℝ) (k : ℕ) (hk : k < 2 ^ (2 * 1)),
      hmul (2 * 1) (fun t => F t.val) ⟨k, hk⟩ =
        (1 / 2) * (F 0 + (if k % 2 = 1 then -1 else 1) * F 1 +
          (if k / 2 = 1 then -1 else 1) * F 2 +
          (if k / 2 = 1 then -1 else 1) * (if k % 2 = 1 then -1 else 1) * F 3) := by
    intro F k hk
    have hk4 : k < 4 := by simpa using hk
    simp only [hmul, Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    interval_cases k <;> simp [hpow, h, Finset.sum_range_succ] <;> ring_nf <;> simp [hs] <;> ring_nf <;>
      norm_num [Real.sq_sqrt]
  let g : Fin 2 → ℕ → ℝ := fun j t =>
    if j = 0 then (if t = 0 ∨ t = 1 then -1 else 0) else (if t = 2 then -1 else if t = 3 then 1 else 0)
  refine ⟨1, 2, fun j t => g j t.val, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have := congrFun hj ⟨0, by norm_num⟩
    have := congrFun hj ⟨2, by norm_num⟩
    fin_cases j <;> simp_all [g]
  · intro j ⟨k, hk⟩
    fin_cases j <;> simp only [g] <;> split_ifs <;> norm_num
  · intro j ⟨k, hk⟩
    rw [H4 (g j) k hk]
    have hk4 : k < 4 := by simpa using hk
    fin_cases j <;> interval_cases k <;> norm_num [g]
  · simp only [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero,
      Fin.sum_univ_two]
    norm_num [g, Finset.sum_range_succ]
  · constructor
    · intro ⟨k, hk⟩
      have hk4 : k < 4 := by simpa using hk
      simp only [Finset.sum_apply, Fin.sum_univ_two]
      interval_cases k <;> norm_num [g]
    · intro ⟨k, hk⟩
      have e : (∑ j, fun t : Fin (2 ^ (2 * 1)) => g j t.val) =
          fun t : Fin (2 ^ (2 * 1)) => (g 0 + g 1) t.val := by
        funext t; simp [Fin.sum_univ_two]
      rw [e, H4 (g 0 + g 1) k hk]
      have hk4 : k < 4 := by simpa using hk
      interval_cases k <;> norm_num [g]
