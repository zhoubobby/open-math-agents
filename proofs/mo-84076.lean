import OMAStatements.S_mo_84076
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_84076.main := by
  intro n
  classical
  have hset : {x : Fin n → ℝ | ∑ i, (x i ^ 2 - x i) ^ 2 = 0} =
      (fun (b : Fin n → Bool) (i : Fin n) => if b i then (1 : ℝ) else 0) '' Set.univ := by
    ext x
    simp only [Set.mem_setOf_eq, Set.image_univ, Set.mem_range]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
    constructor
    · intro h
      refine ⟨fun i => decide (x i = 1), ?_⟩
      funext i
      have hi := h i (Finset.mem_univ i)
      have h1 : x i ^ 2 - x i = 0 := (pow_eq_zero_iff two_ne_zero).mp hi
      have h2 : x i * (x i - 1) = 0 := by linear_combination h1
      rcases mul_eq_zero.mp h2 with h0 | h3
      · have hne : x i ≠ 1 := by
          rw [h0]
          norm_num
        simp [hne, h0]
      · have h4 : x i = 1 := by linarith
        simp [h4]
    · rintro ⟨b, rfl⟩ i _
      by_cases hb : b i <;> simp [hb]
  rw [hset, Set.ncard_image_of_injective _ ?_, Set.ncard_univ, Nat.card_eq_fintype_card]
  · simp
  · intro b c hbc
    funext i
    have hi := congrFun hbc i
    by_cases hb : b i <;> by_cases hc : c i <;> simp_all
