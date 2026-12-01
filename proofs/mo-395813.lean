import OMAStatements.S_mo_395813
import Mathlib

open Metric in
theorem OMA.solution : type_of% @OMA.S_mo_395813.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro c r hr hsub
    exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ hsub
      (fun n => ⟨c n, mem_closedBall_self (hr n)⟩) (isCompact_closedBall _ _)
      (fun n => isClosed_closedBall)
  · intro c r hr hsub
    exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ hsub
      (fun n => ⟨c n, mem_closedBall_self (hr n)⟩) (isCompact_closedBall _ _)
      (fun n => isClosed_closedBall)
  · intro h
    set s := Real.sqrt 2 with hs
    let c : ℕ → ℚ := fun n => (⌊s * 2 ^ n⌋ : ℚ) / 2 ^ n
    let r : ℕ → ℝ := fun n => 3 / 2 ^ n
    have hc : ∀ n, |((c n : ℚ) : ℝ) - s| ≤ 1 / 2 ^ n := by
      intro n
      have hp : (0 : ℝ) < 2 ^ n := by positivity
      have e : ((c n : ℚ) : ℝ) = (⌊s * 2 ^ n⌋ : ℝ) / 2 ^ n := by simp [c]
      rw [e, abs_le]
      have h1 := Int.floor_le (s * 2 ^ n)
      have h2 := Int.lt_floor_add_one (s * 2 ^ n)
      have a1 : (⌊s * 2 ^ n⌋ : ℝ) / 2 ^ n ≤ s := by rw [div_le_iff₀ hp]; exact h1
      have a2 : s - 1 / 2 ^ n ≤ (⌊s * 2 ^ n⌋ : ℝ) / 2 ^ n := by
        rw [le_div_iff₀ hp, sub_mul, one_div_mul_cancel hp.ne']; linarith
      have a3 : (0 : ℝ) < 1 / 2 ^ n := by positivity
      constructor <;> linarith
    have hsub : ∀ n, closedBall (c (n + 1)) (r (n + 1)) ⊆ closedBall (c n) (r n) := by
      intro n x hx
      rw [mem_closedBall, Rat.dist_eq] at hx ⊢
      have h1 := hc n
      have h2 := hc (n + 1)
      simp only [r, pow_succ] at hx h2 ⊢
      have hp : (0 : ℝ) < 2 ^ n := by positivity
      have : |(x : ℝ) - (c n : ℝ)| ≤ |(x : ℝ) - (c (n + 1) : ℝ)| + |((c (n + 1) : ℚ) : ℝ) - s| +
          |((c n : ℚ) : ℝ) - s| := by
        have := abs_sub_le (x : ℝ) (c (n + 1) : ℝ) (c n : ℝ)
        have := abs_sub_le ((c (n + 1) : ℚ) : ℝ) s ((c n : ℚ) : ℝ)
        rw [abs_sub_comm s] at this
        linarith
      have e1 : (3 : ℝ) / (2 ^ n * 2) + 1 / (2 ^ n * 2) + 1 / 2 ^ n = 3 / 2 ^ n := by
        field_simp; ring
      linarith
    obtain ⟨q, hq⟩ := h c r (fun n => by positivity) hsub
    rw [Set.mem_iInter] at hq
    have hbound : ∀ n : ℕ, |(q : ℝ) - s| ≤ 4 / 2 ^ n := by
      intro n
      have h1 := hq n
      rw [mem_closedBall, Rat.dist_eq] at h1
      have h2 := hc n
      have := abs_sub_le (q : ℝ) (c n : ℝ) s
      have e1 : (3 : ℝ) / 2 ^ n + 1 / 2 ^ n = 4 / 2 ^ n := by ring
      simp only [r] at h1
      linarith
    have hzero : (q : ℝ) - s = 0 := by
      by_contra hne
      have hpos : 0 < |(q : ℝ) - s| := abs_pos.mpr hne
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < |(q : ℝ) - s| / 4 by positivity)
        (show (1 / 2 : ℝ) < 1 by norm_num)
      have := hbound n
      rw [one_div_pow] at hn
      have : 4 / (2 : ℝ) ^ n = 4 * (1 / 2 ^ n) := by ring
      linarith
    have hirr : Irrational s := by rw [hs]; exact irrational_sqrt_two
    exact hirr ⟨q, by linarith⟩
