import OMAStatements.S_mo_135946
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_135946.main := by
  intro f g hf hg
  have h0 := hg 0 (by simp)
  have h1 := hg 1 (by simp)
  by_cases e0 : g 0 = 0
  · exact ⟨0, by simp, e0⟩
  by_cases e1 : g 1 = 1
  · exact ⟨1, by simp, e1⟩
  have hF : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun y => f y - y ^ 2 / 2) ((fun z => g z - z) x) (Set.Icc 0 1) x := by
    intro x hx
    have h3 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) (((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2) x :=
      (hasDerivAt_pow 2 x).div_const 2
    have h4 : (((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2) = x := by
      first
        | (norm_num; done)
        | (simp; ring)
    rw [h4] at h3
    exact (hf x hx).sub h3.hasDerivWithinAt
  have hma : (0 : ℝ) < (fun z => g z - z) 0 := by
    rcases h0.1.lt_or_eq with h | h
    · simpa using h
    · exact absurd h.symm e0
  have hmb : (fun z => g z - z) 1 < (0 : ℝ) := by
    rcases h1.2.lt_or_eq with h | h
    · simpa using h
    · exact absurd h e1
  obtain ⟨x, hx, hxe⟩ := exists_hasDerivWithinAt_eq_of_lt_of_gt zero_le_one hF hma hmb
  exact ⟨x, Set.Ioo_subset_Icc_self hx, sub_eq_zero.mp hxe⟩
