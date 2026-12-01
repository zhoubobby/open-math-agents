import OMAStatements.S_mo_446985
import Mathlib

open OMA.S_mo_446985 in
theorem OMA.solution : type_of% @OMA.S_mo_446985.main := by
  have hadd : ∀ (ord c : List ℕ) (t s : ℕ),
      run ord c (t + s) = (run ord c t).bind (fun d => run ord d s) := by
    intro ord c t s
    induction s with
    | zero => simp [run]
    | succ s ih =>
      show (run ord c (t + s)).bind (next ord) = _
      rw [ih, Option.bind_assoc]
      rfl
  have key : ∀ (ord c : List ℕ) (T : ℕ), 0 < T → run ord c T = some c →
      (∀ r < T, (run ord c r).isSome) → IsPMM ord c := by
    intro ord c T hT0 hT hr t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      by_cases ht : t < T
      · exact hr t ht
      · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp ht)
        rw [hadd, hT]
        exact ih s (by omega)
  intro M hM
  simp only [Finset.mem_insert, Finset.mem_singleton] at hM
  rcases hM with rfl | rfl | rfl | rfl
  · exact ⟨[2, 1], [2, 0], by decide, rfl, key _ _ 2 (by norm_num) (by decide +kernel)
      (by decide +kernel)⟩
  · exact ⟨[1, 2, 4, 3], [1, 1, 3, 0], by decide, rfl, key _ _ 6 (by norm_num) (by decide +kernel)
      (by decide +kernel)⟩
  · exact ⟨[1, 4, 2, 6, 3, 5], [0, 0, 1, 6, 1, 2], by decide, rfl, key _ _ 12 (by norm_num)
      (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨[8, 1, 6, 3, 4, 5, 2, 7], [2, 1, 3, 3, 2, 4, 2, 0], by decide, rfl,
      key _ _ 12 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
