import OMAStatements.S_arxiv_2602_22104
import Mathlib

open Filter in
theorem OMA.solution : type_of% @OMA.S_arxiv_2602_22104.main := by
  intro C d hC hd
  constructor
  · rintro ⟨δ, hδ, m, hm, hδm⟩
    by_contra hd3
    push Not at hd3
    set S : ℕ → ℝ := fun n => ∑ k ∈ Finset.Icc 1 n, δ k with hSdef
    have hSs : ∀ n, S (n + 1) = S n + δ (n + 1) := by
      intro n; simp only [hSdef]; rw [Finset.sum_Icc_succ_top (by omega)]
    have hnn : ∀ n, 1 ≤ n → 0 ≤ δ n := by
      intro n hn
      refine le_trans ?_ (hδ n hn)
      have : (0 : ℝ) < (n : ℝ) ^ (1 - (d : ℤ)) := zpow_pos (by exact_mod_cast hn) _
      positivity
    have hlow : ∀ n, 1 ≤ n → C / n * S n ^ 2 ≤ δ n := by
      intro n hn
      refine le_trans ?_ (hδ n hn)
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hz : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (1 - (d : ℤ)) := by
        rw [← zpow_neg_one]
        exact zpow_le_zpow_right₀ hn1 (by omega)
      have := mul_le_mul_of_nonneg_right hz (sq_nonneg (S n))
      have := mul_le_mul_of_nonneg_left this hC.le
      calc C / n * S n ^ 2 = C * ((n : ℝ)⁻¹ * S n ^ 2) := by ring
        _ ≤ C * ((n : ℝ) ^ (1 - (d : ℤ)) * S n ^ 2) := this
        _ = _ := by ring
    have hmono : ∀ n j, S n ≤ S (n + j) := by
      intro n j
      induction j with
      | zero => simp
      | succ j ih => rw [← add_assoc, hSs]; linarith [hnn (n + j + 1) (by omega)]
    have hpos : 0 < S m := by
      have hδpos : 0 < δ m := lt_of_le_of_ne (hnn m hm) (Ne.symm hδm)
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
      rw [hSs]
      have : 0 ≤ S m' := by
        simp only [hSdef]
        exact Finset.sum_nonneg fun k hk => hnn k (Finset.mem_Icc.mp hk).1
      linarith
    have hstep : ∀ j : ℕ, C / ((m : ℝ) + 1) * (1 / ((j : ℝ) + 1)) ≤
        1 / S (m + j) - 1 / S (m + j + 1) := by
      intro j
      have h1 : 0 < S (m + j) := lt_of_lt_of_le hpos (hmono m j)
      have h2 : S (m + j) ≤ S (m + j + 1) := hmono (m + j) 1
      have h2' : 0 < S (m + j + 1) := lt_of_lt_of_le h1 h2
      have hl := hlow (m + j + 1) (by omega)
      rw [hSs] at hl ⊢
      push_cast at hl ⊢
      have hden : (0 : ℝ) < m + j + 1 := by positivity
      have key : C / ((m : ℝ) + j + 1) ≤ 1 / S (m + j) - 1 / (S (m + j) + δ (m + j + 1)) := by
        rw [div_sub_div _ _ h1.ne' (by rw [← hSs]; exact h2'.ne')]
        rw [div_le_div_iff₀ hden (by rw [← hSs]; positivity)]
        rw [← hSs] at hl ⊢
        have hδ' : δ (m + j + 1) = S (m + j + 1) - S (m + j) := by rw [hSs]; ring
        have : C / ((m : ℝ) + j + 1) * S (m + j + 1) ^ 2 ≤ δ (m + j + 1) := by
          convert hl using 2
        rw [div_mul_eq_mul_div, div_le_iff₀ hden] at this
        nlinarith [mul_le_mul_of_nonneg_left h2 (le_of_lt h2'), h1, h2']
      refine le_trans ?_ key
      rw [div_mul_div_comm, mul_one]
      apply div_le_div_of_nonneg_left hC.le hden
      nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hsum : ∀ N : ℕ, C / ((m : ℝ) + 1) * ∑ j ∈ Finset.range N, (1 / ((j : ℝ) + 1)) ≤ 1 / S m := by
      intro N
      rw [Finset.mul_sum]
      have htel : ∑ j ∈ Finset.range N, (1 / S (m + j) - 1 / S (m + j + 1)) =
          1 / S m - 1 / S (m + N) := by
        have := Finset.sum_range_sub' (fun j => 1 / S (m + j)) N
        simpa [add_assoc] using this
      have hlast : 0 ≤ 1 / S (m + N) := by
        have := lt_of_lt_of_le hpos (hmono m N); positivity
      calc ∑ j ∈ Finset.range N, C / ((m : ℝ) + 1) * (1 / ((j : ℝ) + 1))
          ≤ ∑ j ∈ Finset.range N, (1 / S (m + j) - 1 / S (m + j + 1)) :=
            Finset.sum_le_sum fun j _ => hstep j
        _ = 1 / S m - 1 / S (m + N) := htel
        _ ≤ 1 / S m := by linarith
    have htend := Filter.Tendsto.const_mul_atTop (show 0 < C / ((m : ℝ) + 1) by positivity)
      Real.tendsto_sum_range_one_div_nat_succ_atTop
    obtain ⟨N, hN⟩ := (htend.eventually (eventually_gt_atTop (1 / S m))).exists
    linarith [hsum N]
  · intro hd3
    set ε := 1 / (4 * C) with hε
    have hεpos : 0 < ε := by positivity
    refine ⟨fun k => ε / (k : ℝ) ^ 2, fun n hn => ?_, 1, le_rfl, by simp; exact hεpos.ne'⟩
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hS : ∑ k ∈ Finset.Icc 1 n, ε / (k : ℝ) ^ 2 ≤ 2 * ε := by
      have hsub : Finset.Icc 1 n ⊆ Finset.Ioo 0 (n + 1) := by
        intro k hk; simp only [Finset.mem_Icc, Finset.mem_Ioo] at hk ⊢; omega
      have h1 := sum_Ioo_inv_sq_le (α := ℝ) 0 (n + 1)
      have h2 : ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) ^ 2)⁻¹ ≤ ∑ k ∈ Finset.Ioo 0 (n + 1), ((k : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      simp only [div_eq_mul_inv]
      rw [← Finset.mul_sum]
      have : ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) ^ 2)⁻¹ ≤ 2 := by
        have := h2.trans h1; simpa using this
      nlinarith
    have hS0 : 0 ≤ ∑ k ∈ Finset.Icc 1 n, ε / (k : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    have hz : (n : ℝ) ^ (1 - (d : ℤ)) ≤ (n : ℝ) ^ (-2 : ℤ) :=
      zpow_le_zpow_right₀ hn1 (by omega)
    have hz2 : (n : ℝ) ^ (-2 : ℤ) = 1 / (n : ℝ) ^ 2 := by simp [zpow_neg]
    have hzpos : 0 < (n : ℝ) ^ (1 - (d : ℤ)) := zpow_pos (by linarith) _
    calc C * (n : ℝ) ^ (1 - (d : ℤ)) * (∑ k ∈ Finset.Icc 1 n, ε / (k : ℝ) ^ 2) ^ 2
        ≤ C * (1 / (n : ℝ) ^ 2) * (2 * ε) ^ 2 := by
          rw [← hz2]
          apply mul_le_mul (mul_le_mul_of_nonneg_left hz hC.le)
            (pow_le_pow_left₀ hS0 hS 2) (sq_nonneg _) (by positivity)
      _ = ε / (n : ℝ) ^ 2 := by
          rw [hε]; field_simp; ring
