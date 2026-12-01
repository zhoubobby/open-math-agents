import OMAStatements.S_mo_235223
import Mathlib

open MeasureTheory Set Metric in
theorem OMA.solution : type_of% @OMA.S_mo_235223.main := by
  intro n d
  have hsub : Set.pi univ (fun _ : Fin n => ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ⊆
      OMA.S_mo_235223.config n d := by
    intro x hx
    simp only [Set.mem_pi, Set.mem_univ, true_implies, mem_ball, dist_zero_right] at hx
    refine ⟨fun i => by linarith [hx i], fun i j => ?_⟩
    calc ‖x i - x j‖ ≤ ‖x i‖ + ‖x j‖ := norm_sub_le _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add (hx i) (hx j)
      _ = 1 := by norm_num
  have hvol : volume (Set.pi univ (fun _ : Fin n => ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))) =
      volume (ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ^ n := by
    rw [volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : volume (ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ^ n ≤
      volume (OMA.S_mo_235223.config n d) := hvol ▸ measure_mono hsub
  refine ⟨h1, le_of_eq_of_le ?_ h1⟩
  rw [Measure.addHaar_ball_of_pos _ _ (by norm_num : (0 : ℝ) < 1 / 2), finrank_euclideanSpace_fin,
    mul_pow]
  congr 1
  rw [ENNReal.ofReal_pow (by norm_num), ← pow_mul, mul_comm d n]
  congr 1
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  simp
