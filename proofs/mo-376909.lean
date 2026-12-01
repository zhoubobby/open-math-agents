import OMAStatements.S_mo_376909
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_376909.main := by
  have hr : ‖(1 / 2 : ℝ)‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num
  have g0 := hasSum_choose_mul_geometric_of_norm_lt_one 0 hr
  have g1 := hasSum_choose_mul_geometric_of_norm_lt_one 1 hr
  have g2 := hasSum_choose_mul_geometric_of_norm_lt_one 2 hr
  -- sums of (1/2)^n, (n+1)(1/2)^n, C(n+2,2)(1/2)^n
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.choose_one_right] at g0 g1
  norm_num at g0 g1 g2
  have conv : ∀ {f g : ℕ → ℝ} {a b : ℝ}, HasSum f a → (∀ n, f n = g n) → a = b → HasSum g b := by
    intro f g a b h hfg hab
    rw [← hab, show g = f from funext fun n => (hfg n).symm]
    exact h
  let q : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ (n + 1)
  have hq0 : HasSum q 1 := by
    exact conv (g0.mul_left (1 / 2)) (fun n => by simp [q, pow_succ]; ring) (by norm_num)
  have hq1 : HasSum (fun n : ℕ => (n : ℝ) * q n) 1 := by
    exact conv ((g1.sub g0).mul_left (1 / 2)) (fun n => by simp [q, pow_succ]; ring) (by norm_num)
  have hq2 : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * q n) 3 := by
    exact conv (((g2.mul_left 2).sub ((g1.mul_left 3).sub g0)).mul_left (1 / 2))
      (fun n => by simp only [q]; rw [Nat.cast_choose_two]; push_cast; ring) (by norm_num)
  let d : ℕ → ℝ := fun n => if n = 1 then 1 else 0
  have hd0 : HasSum d 1 := by
    have := hasSum_ite_eq 1 (1 : ℝ)
    simpa [d, eq_comm] using this
  have hd1 : HasSum (fun n : ℕ => (n : ℝ) * d n) 1 := by
    exact conv (hasSum_ite_eq 1 (1 : ℝ)) (fun n => by
      simp only [d]; split_ifs with h1 h2 h2 <;> simp_all) rfl
  have hd2 : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * d n) 1 := by
    exact conv (hasSum_ite_eq 1 (1 : ℝ)) (fun n => by
      simp only [d]; split_ifs with h1 h2 h2 <;> simp_all) rfl
  refine ⟨fun n => 3 / 4 * d n + 1 / 4 * q n, 1, 3 / 4 + 1 / 4 * 3, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have : 0 < q n := by positivity
    have : 0 ≤ d n := by simp only [d]; split_ifs <;> norm_num
    positivity
  · exact conv ((hd0.mul_left (3 / 4)).add (hq0.mul_left (1 / 4))) (fun n => rfl) (by norm_num)
  · exact conv ((hd1.mul_left (3 / 4)).add (hq1.mul_left (1 / 4))) (fun n => by ring) (by norm_num)
  · exact conv ((hd2.mul_left (3 / 4)).add (hq2.mul_left (1 / 4))) (fun n => by ring) (by norm_num)
  · norm_num
