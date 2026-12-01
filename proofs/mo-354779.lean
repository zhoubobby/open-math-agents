import OMAStatements.S_mo_354779
import Mathlib

open OMA.S_mo_354779 in
theorem OMA.solution : type_of% @OMA.S_mo_354779.main := by
  intro n aP aM c ha
  constructor
  · intro hx u v hu hv
    have h := hx (u - v)
    have hle : ∑ i, (if 0 ≤ (u - v) i then aP i else aM i) * ((u - v) i) ^ 2 ≤
        ∑ i, (aP i * (u i) ^ 2 + aM i * (v i) ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      have hP := (ha i).1
      have hM := (ha i).2
      have hui := hu i
      have hvi := hv i
      simp only [Pi.sub_apply]
      split_ifs with hs
      · have : (u i - v i) ^ 2 ≤ (u i) ^ 2 := by nlinarith
        nlinarith [mul_nonneg hM.le (sq_nonneg (v i))]
      · have : (u i - v i) ^ 2 ≤ (v i) ^ 2 := by nlinarith
        nlinarith [mul_nonneg hP.le (sq_nonneg (u i))]
    linarith
  · intro h x
    let u : Fin n → ℝ := fun i => max (x i) 0
    let v : Fin n → ℝ := fun i => max (-x i) 0
    have huv : u - v = x := by
      funext i
      simp only [Pi.sub_apply, u, v]
      rcases le_total 0 (x i) with hx | hx
      · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
      · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
    have hh := h u v (fun i => le_max_right _ _) (fun i => le_max_right _ _)
    rw [huv] at hh
    have heq : ∑ i, (aP i * (u i) ^ 2 + aM i * (v i) ^ 2) =
        ∑ i, (if 0 ≤ x i then aP i else aM i) * (x i) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [u, v]
      split_ifs with hs
      · rw [max_eq_left hs, max_eq_right (by linarith)]; ring
      · push_neg at hs
        rw [max_eq_right hs.le, max_eq_left (by linarith)]; ring
    linarith
