import OMAStatements.S_mo_198982
import Mathlib

open OMA.S_mo_198982 in
theorem OMA.solution : type_of% @OMA.S_mo_198982.main := by
  have key : ∀ n : ℕ, (∀ i : ℤ, (n : ℤ) < |i| → (rule90^[n] single) i = false) ∧
      (rule90^[n] single) n = true := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun i hi => ?_, by simp [single]⟩
      simp only [Function.iterate_zero, id, single, decide_eq_false_iff_not]
      intro h; subst h; simp at hi
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [Function.iterate_succ_apply']
        simp only [rule90]
        rw [h1 (i - 1) (by cases abs_cases i <;> cases abs_cases (i - 1) <;> push_cast at hi ⊢ <;> omega),
          h1 (i + 1) (by cases abs_cases i <;> cases abs_cases (i + 1) <;> push_cast at hi ⊢ <;> omega)]
        rfl
      · rw [Function.iterate_succ_apply']
        simp only [rule90]
        push_cast
        rw [show (n : ℤ) + 1 - 1 = n by ring, h2,
          h1 ((n : ℤ) + 1 + 1) (by rw [abs_of_pos (by omega)]; omega)]
        rfl
  intro n hn heq
  have := (key n).2
  rw [heq] at this
  simp [single] at this
  omega
