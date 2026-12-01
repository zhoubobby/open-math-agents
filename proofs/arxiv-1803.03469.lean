import OMAStatements.S_arxiv_1803_03469
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_03469.main := by
  intro N q hmono hbd
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  set J := (Finset.Icc 1 (N - 1)).filter (fun k => 1 / Real.sqrt N < |q (k + 1) - q k|) with hJ
  have hsq : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have hd : ∀ k ∈ Finset.Icc 1 (N - 1), 0 ≤ q (k + 1) - q k := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have := hmono k (k + 1) hk.1 (by omega) (by omega)
    linarith
  have htel : ∀ M : ℕ, ∑ k ∈ Finset.Icc 1 M, (q (k + 1) - q k) = q (M + 1) - q 1 := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]; ring
  have hsum_le : ∑ k ∈ J, (q (k + 1) - q k) ≤ 1 := by
    calc ∑ k ∈ J, (q (k + 1) - q k) ≤ ∑ k ∈ Finset.Icc 1 (N - 1), (q (k + 1) - q k) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun k hk _ => hd k hk)
      _ = q N - q 1 := by rw [htel, Nat.sub_add_cancel hN]
      _ ≤ 1 := by
          have h1 := hbd N hN le_rfl
          have h2 := hbd 1 le_rfl hN
          linarith [h1.2, h2.1]
  have hsum_ge : (J.card : ℝ) * (1 / Real.sqrt N) ≤ ∑ k ∈ J, (q (k + 1) - q k) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro k hk
    rw [hJ, Finset.mem_filter] at hk
    have hk0 := hd k hk.1
    rw [abs_of_nonneg hk0] at hk
    exact hk.2.le
  have hcard : (J.card : ℝ) ≤ Real.sqrt N := by
    have h := le_trans hsum_ge hsum_le
    rw [mul_one_div, div_le_one hsq] at h
    exact h
  exact Nat.le_floor hcard
