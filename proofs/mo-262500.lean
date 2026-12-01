import OMAStatements.S_mo_262500
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_262500.main := by
  intro n q i hq hi hsum
  have c2 : ∀ m : ℕ, (m + 1).choose 2 = m.choose 2 + m := by
    intro m
    rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
  have sup : ∀ x y : ℕ, (x + 1).choose 2 + (y + 1).choose 2 ≤ (x + y + 1).choose 2 := by
    intro x y
    induction y with
    | zero => simp
    | succ y ih =>
      rw [show x + (y + 1) + 1 = (x + y + 1) + 1 by ring, c2 (x + y + 1), c2 (y + 1)]
      omega
  have gen : ∀ s : Finset (Fin q),
      ∑ j ∈ s, (i j).choose 2 ≤ (∑ j ∈ s, (i j - 1) + 1).choose 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hia : i a = (i a - 1) + 1 := by have := hi a; omega
      calc (i a).choose 2 + ∑ j ∈ s, (i j).choose 2
          ≤ (i a - 1 + 1).choose 2 + (∑ j ∈ s, (i j - 1) + 1).choose 2 := by
            rw [← hia]; omega
        _ ≤ (i a - 1 + ∑ j ∈ s, (i j - 1) + 1).choose 2 := sup _ _
  have hsub : ∑ j, (i j - 1) = n - q := by
    rw [Finset.sum_tsub_distrib _ (fun j _ => hi j), hsum]
    simp
  have := gen Finset.univ
  rw [hsub] at this
  exact this
