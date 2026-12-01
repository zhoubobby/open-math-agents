import OMAStatements.S_mo_247975
import Mathlib

open Set

theorem OMA.solution : type_of% @OMA.S_mo_247975.main := by
  rintro ⟨Φ, h₁, h₂, hc1, hc2, -, hrep⟩
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hne : h₂ 0 ≠ h₂ 1 := by
    intro h
    have e0 := hrep 1 m1 0 m0
    have e1 := hrep 1 m1 1 m1
    rw [h] at e0
    rw [← e0] at e1
    norm_num at e1
  set δ := |h₂ 1 - h₂ 0| with hδ
  have hδpos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  set m := (h₂ 0 + h₂ 1) / 2 with hm
  have hIVT : uIcc (h₂ 0) (h₂ 1) ⊆ h₂ '' Icc 0 1 := by
    have := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1) (f := h₂)
      (by rw [uIcc_of_le zero_le_one]; exact hc2)
    rwa [uIcc_of_le zero_le_one] at this
  have hmem : ∀ v, |v - m| < δ / 2 → v ∈ uIcc (h₂ 0) (h₂ 1) := by
    intro v hv
    rw [mem_uIcc]
    rcases le_total (h₂ 0) (h₂ 1) with h | h
    · left
      rw [abs_of_nonneg (by linarith)] at hδ
      rw [abs_lt] at hv
      constructor <;> linarith
    · right
      rw [abs_of_nonpos (by linarith)] at hδ
      rw [abs_lt] at hv
      constructor <;> linarith
  obtain ⟨ys, hys, hys2⟩ := hIVT (hmem m (by rw [sub_self, abs_zero]; linarith))
  have hys0 : 0 < ys := by
    rcases eq_or_lt_of_le hys.1 with h | h
    · exfalso
      rw [← h] at hys2
      have : h₂ 0 = h₂ 1 := by rw [hm] at hys2; linarith
      exact hne this
    · exact h
  have hcont := hc1 0 m0
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨η, hη, hη2⟩ := hcont (δ / 2) (by linarith)
  set x := min (η / 2) 1 with hx
  have hx0 : 0 < x := lt_min (by linarith) one_pos
  have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx0.le, min_le_right _ _⟩
  have hdist : dist (h₁ x) (h₁ 0) < δ / 2 := by
    apply hη2 hxI
    rw [Real.dist_eq, sub_zero, abs_of_pos hx0]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  rw [Real.dist_eq] at hdist
  obtain ⟨y', hy', hy'2⟩ := hIVT (hmem (h₁ x + m - h₁ 0) (by
    rw [show h₁ x + m - h₁ 0 - m = h₁ x - h₁ 0 by ring]; exact hdist))
  have e1 := hrep x hxI ys hys
  have e2 := hrep 0 m0 y' hy'
  rw [show h₁ x + h₂ ys = h₁ 0 + h₂ y' by rw [hys2, hy'2]; ring, ← e2, zero_mul] at e1
  have : 0 < x * ys := mul_pos hx0 hys0
  linarith
