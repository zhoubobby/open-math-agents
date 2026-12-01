import OMAStatements.S_mo_483166
import Mathlib

open OMA.S_mo_483166 in
theorem OMA.solution : type_of% @OMA.S_mo_483166.main := by
  intro μ₀ hadd huniv hfin h01 A hA
  let t : ℕ → ℝ := fun n => A.indicator (fun m => (1 / 2 : ℝ) ^ (m + 1)) (n + 1)
  let g : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ (n + 2)
  have hg_eq : g = fun n => (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n := by
    funext n; simp only [g]; ring
  have hgs : Summable g := by
    rw [hg_eq]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hgsum : ∑' n, g n = 1 / 2 := by
    rw [hg_eq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have ht0 : ∀ n, 0 ≤ t n := fun n => Set.indicator_nonneg (fun _ _ => by positivity) _
  have htg : ∀ n, t n ≤ g n := by
    intro n
    simp only [t, g, Set.indicator]
    split_ifs
    · exact le_of_eq (by ring)
    · positivity
  have hts : Summable t := Summable.of_nonneg_of_le ht0 htg hgs
  have hmu : mu μ₀ A = μ₀ A / 2 + ∑' n, t n := rfl
  -- complement additivity
  have hcompl : μ₀ A + μ₀ Aᶜ = 1 := by
    rw [← hadd A Aᶜ disjoint_compl_right, Set.union_compl_self, huniv]
  rcases h01 A with h0 | h1
  · -- the sum must be 1/2, so every m >= 1 is in A
    rw [hmu, h0, zero_div, zero_add] at hA
    have hall : ∀ n, n + 1 ∈ A := by
      intro n
      by_contra hn
      have hlt : t n < g n := by
        simp only [t, g, Set.indicator_of_notMem hn]; positivity
      have := Summable.tsum_lt_tsum_of_nonneg ht0 htg hlt hgs
      linarith
    have hAc : (Aᶜ).Finite := by
      apply (Set.finite_singleton 0).subset
      intro m hm
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · rfl
      · exfalso
        obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
        exact hm (hall n)
    have := hfin _ hAc
    linarith
  · rw [hmu, h1] at hA
    have hS : ∑' n, t n = 0 := by linarith
    have hnone : ∀ n, n + 1 ∉ A := by
      intro n hn
      have hlt : (fun _ : ℕ => (0 : ℝ)) n < t n := by
        simp only [t, Set.indicator_of_mem hn]; positivity
      have := Summable.tsum_lt_tsum_of_nonneg (fun _ => le_refl 0) ht0 hlt hts
      simp at this
      linarith
    have hAf : A.Finite := by
      apply (Set.finite_singleton 0).subset
      intro m hm
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · rfl
      · exfalso
        obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
        exact hnone n hm
    have := hfin _ hAf
    linarith
