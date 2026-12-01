import OMAStatements.S_mo_294627
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_294627.main := by
  intro x hx
  let g : ℤ → ℝ := fun n => Real.exp (-(x / 2) * |(n : ℝ)|)
  have hr : Real.exp (-(x / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeo : Summable (fun n : ℕ => Real.exp (-(x / 2)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le hr
  have hg : Summable g := by
    apply Summable.of_nat_of_neg
    · refine hgeo.congr (fun n => ?_)
      simp only [g, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      rw [← Real.exp_nat_mul]; ring_nf
    · refine hgeo.congr (fun n => ?_)
      simp only [g, Int.cast_neg, Int.cast_natCast, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      rw [← Real.exp_nat_mul]; ring_nf
  have hprod : Summable (fun q : ℤ × ℤ => g q.1 * g q.2) :=
    hg.mul_of_nonneg hg (fun n => (Real.exp_pos _).le) (fun n => (Real.exp_pos _).le)
  refine Summable.of_nonneg_of_le (fun q => (Real.exp_pos _).le) (fun q => ?_) hprod
  simp only [g, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hs : (|(q.1 : ℝ)| + |(q.2 : ℝ)|) / 2 ≤ Real.sqrt ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    have h1 := sq_abs (q.1 : ℝ)
    have h2 := sq_abs (q.2 : ℝ)
    nlinarith [sq_nonneg (|(q.1 : ℝ)| - |(q.2 : ℝ)|), abs_nonneg (q.1 : ℝ), abs_nonneg (q.2 : ℝ)]
  nlinarith
