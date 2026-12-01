import OMAStatements.S_arxiv_2404_00479
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_00479.main := by
  intro p a b hp ha hb
  have hp1 : (1 : ℝ) ≤ p - 1 := by linarith
  have hpow : ∀ x : ℝ, 0 ≤ x → x ^ (p - 2) * x = x ^ (p - 1) := by
    intro x hx
    rw [← Real.rpow_add_one' hx (by linarith)]
    ring_nf
  have hmaxa : a ^ (p - 2) ≤ max (a ^ (p - 2)) (b ^ (p - 2)) := le_max_left _ _
  have hmaxb : b ^ (p - 2) ≤ max (a ^ (p - 2)) (b ^ (p - 2)) := le_max_right _ _
  have hapos : 0 ≤ a ^ (p - 2) := Real.rpow_nonneg ha _
  have hbpos : 0 ≤ b ^ (p - 2) := Real.rpow_nonneg hb _
  by_cases hab : b ≤ a
  · rw [abs_of_nonneg (by linarith), hpow (a - b) (by linarith)]
    have key : a ^ (p - 1) - (a - b) ^ (p - 1) ≤ (p - 1) * a ^ (p - 2) * b := by
      rcases eq_or_lt_of_le ha with h0 | hpos
      · subst h0
        have hb0 : b = 0 := by linarith
        subst hb0
        simp
      · have hs : -1 ≤ -(b / a) := by
          rw [neg_le_neg_iff, div_le_one hpos]; exact hab
        have hB := one_add_mul_self_le_rpow_one_add hs hp1
        have e1 : (a - b) ^ (p - 1) = a ^ (p - 1) * (1 + -(b / a)) ^ (p - 1) := by
          have hnn : (0 : ℝ) ≤ 1 + -(b / a) := by
            have : b / a ≤ 1 := (div_le_one hpos).mpr hab
            linarith
          rw [← Real.mul_rpow ha hnn]
          congr 1
          field_simp
          ring
        have e2 : a ^ (p - 1) = a ^ (p - 2) * a := (hpow a ha).symm
        rw [e1]
        have hA : 0 ≤ a ^ (p - 1) := Real.rpow_nonneg ha _
        have h3 : a ^ (p - 1) * (1 + (p - 1) * -(b / a)) ≤ a ^ (p - 1) * (1 + -(b / a)) ^ (p - 1) :=
          mul_le_mul_of_nonneg_left hB hA
        have h4 : a ^ (p - 1) * (1 + (p - 1) * -(b / a)) = a ^ (p - 1) - (p - 1) * a ^ (p - 2) * b := by
          rw [e2]; field_simp; ring
        linarith
    have : (p - 1) * a ^ (p - 2) * b ≤ (p - 1) * max (a ^ (p - 2)) (b ^ (p - 2)) * b := by
      have := mul_le_mul_of_nonneg_left hmaxa (by linarith : (0 : ℝ) ≤ p - 1)
      exact mul_le_mul_of_nonneg_right this hb
    linarith
  · push Not at hab
    rw [abs_of_neg (by linarith)]
    have hsuper : a ^ (p - 1) + (b - a) ^ (p - 1) ≤ b ^ (p - 1) := by
      have hba : 0 ≤ b - a := by linarith
      have h := NNReal.add_rpow_le_rpow_add a.toNNReal (b - a).toNNReal hp1
      have h' := NNReal.coe_le_coe.mpr h
      rw [NNReal.coe_add, NNReal.coe_rpow, NNReal.coe_rpow, NNReal.coe_rpow, NNReal.coe_add,
        Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hba] at h'
      have e : a + (b - a) = b := by ring
      rw [e] at h'
      exact h'
    have hb1 : b ^ (p - 1) ≤ (p - 1) * b ^ (p - 2) * b := by
      rw [← hpow b hb]
      have : 0 ≤ b ^ (p - 2) * b := mul_nonneg hbpos hb
      nlinarith
    have : (p - 1) * b ^ (p - 2) * b ≤ (p - 1) * max (a ^ (p - 2)) (b ^ (p - 2)) * b := by
      have := mul_le_mul_of_nonneg_left hmaxb (by linarith : (0 : ℝ) ≤ p - 1)
      exact mul_le_mul_of_nonneg_right this hb
    have hrw : a ^ (p - 1) - (-(a - b)) ^ (p - 2) * (a - b) = a ^ (p - 1) + (b - a) ^ (p - 1) := by
      rw [neg_sub, ← hpow (b - a) (by linarith)]; ring
    rw [hrw]
    linarith
