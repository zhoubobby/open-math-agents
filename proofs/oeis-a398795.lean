import OMAStatements.S_oeis_a398795
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a398795.main := by
  refine ⟨?_, ⟨5, by norm_num, by decide +kernel, by decide +kernel⟩⟩
  intro q x y hxy
  have h1 : OMA.S_oeis_a398795.meanChange q x y = ((1 + (q : ℚ))/4) * (y-x) := by
    unfold OMA.S_oeis_a398795.meanChange OMA.S_oeis_a398795.branch
    simp only [Bool.false_eq_true, if_false, if_true]
    ring
  refine ⟨h1, ?_⟩
  rw [h1]
  have hne : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  constructor
  · intro h
    have h2 : ((q:ℚ) - 3) * (y - x) = 0 := by linear_combination 4 * h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · have : (q:ℚ) = 3 := by linarith
      exact_mod_cast this
    · exact absurd h3 hne
  · intro h
    subst h
    push_cast
    ring
