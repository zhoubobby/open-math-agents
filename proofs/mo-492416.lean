import OMAStatements.S_mo_492416
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_492416.main := by
  have hF : ∀ a : ℕ, HasSum (fun n : ℕ => (2 : ℝ) ^ a * (n.choose a : ℝ) * (1 / 3 : ℝ) ^ n) (3 / 2) := by
    intro a
    rw [← hasSum_nat_add_iff' a]
    have hz : ∑ i ∈ Finset.range a, (2 : ℝ) ^ a * (i.choose a : ℝ) * (1 / 3 : ℝ) ^ i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]
      simp
    rw [hz, sub_zero]
    have h := (hasSum_choose_mul_geometric_of_norm_lt_one a (r := (1 / 3 : ℝ))
      (by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num)).mul_left ((2 / 3 : ℝ) ^ a)
    have e1 : (fun m : ℕ => (2 : ℝ) ^ a * (((m + a).choose a : ℕ) : ℝ) * (1 / 3 : ℝ) ^ (m + a)) =
        (fun i : ℕ => (2 / 3 : ℝ) ^ a * ((((i + a).choose a : ℕ) : ℝ) * (1 / 3 : ℝ) ^ i)) := by
      funext m
      rw [pow_add]
      simp only [div_pow, one_pow]
      field_simp
    have e2 : (2 / 3 : ℝ) ^ a * (1 / (1 - 1 / 3) ^ (a + 1)) = 3 / 2 := by
      rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, pow_succ]
      have : (0 : ℝ) < (2 / 3) ^ a := by positivity
      field_simp
    show HasSum (fun m : ℕ => (2 : ℝ) ^ a * (((m + a).choose a : ℕ) : ℝ) * (1 / 3 : ℝ) ^ (m + a)) (3 / 2)
    rw [e1, ← e2]
    exact h
  intro a b
  have := (hF a).sub (hF b)
  rw [sub_self] at this
  have e : (fun n : ℕ => ((2 : ℝ) ^ a * (n.choose a : ℝ) - (2 : ℝ) ^ b * (n.choose b : ℝ)) * (1 / 3 : ℝ) ^ n) =
      (fun n : ℕ => (2 : ℝ) ^ a * (n.choose a : ℝ) * (1 / 3 : ℝ) ^ n -
        (2 : ℝ) ^ b * (n.choose b : ℝ) * (1 / 3 : ℝ) ^ n) := by
    funext n; ring
  rw [e]
  exact this
