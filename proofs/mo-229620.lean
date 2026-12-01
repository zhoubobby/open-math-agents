import OMAStatements.S_mo_229620
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_229620.main := by
  intro q hq
  set P : ℕ → ℂ := fun n => ∏ k ∈ Finset.Icc 1 n, (1 - q ^ k) with hP
  have hne : ∀ k : ℕ, 1 - q ^ k ≠ 0 ∨ k = 0 := by
    intro k
    rcases Nat.eq_zero_or_pos k with h | h
    · right; exact h
    · left
      intro h0
      have : ‖q ^ k‖ = 1 := by rw [← (sub_eq_zero.mp h0), norm_one]
      rw [norm_pow] at this
      have : ‖q‖ ^ k < 1 := pow_lt_one₀ (norm_nonneg _) hq h.ne'
      linarith
  have hPne : ∀ n, P n ≠ 0 := by
    intro n
    rw [hP, Finset.prod_ne_zero_iff]
    intro k hk
    rcases hne k with h | h
    · exact h
    · exact absurd h (by simp at hk; omega)
  have hsucc : ∀ n, P (n + 1) = P n * (1 - q ^ (n + 1)) := by
    intro n
    simp only [hP]
    rw [Finset.prod_Icc_succ_top (by omega)]
  have hratio : ∀ n, ‖(P n)⁻¹‖ / ‖(P (n + 1))⁻¹‖ = ‖1 - q ^ (n + 1)‖ := by
    intro n
    rw [hsucc, norm_inv, norm_inv, norm_mul]
    have h1 : ‖P n‖ ≠ 0 := norm_ne_zero_iff.mpr (hPne n)
    have h2 : ‖1 - q ^ (n + 1)‖ ≠ 0 := by
      rw [norm_ne_zero_iff]
      rcases hne (n + 1) with h | h
      · exact h
      · omega
    field_simp
  have hlim : Tendsto (fun n : ℕ => ‖1 - q ^ (n + 1)‖) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => q ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp (tendsto_add_atTop_nat 1)
    have := (h0.const_sub 1).norm
    simpa using this
  have key := FormalMultilinearSeries.ofScalars_radius_eq_of_tendsto ℂ (fun n => (P n)⁻¹)
    (r := 1) one_ne_zero (by
      simp only [NNReal.coe_one]
      refine hlim.congr fun n => ?_
      exact (hratio n).symm)
  simpa using key
