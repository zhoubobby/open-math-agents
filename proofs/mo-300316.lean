import OMAStatements.S_mo_300316
import Mathlib

open OMA.S_mo_300316 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_300316.main := by
  intro n hn
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by norm_cast
  refine ⟨fun X Y hX hY => ⟨?_, ?_⟩, fun X Y Z => ?_, ?_⟩
  · simp only [sprod, trace_sub, trace_add, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
    rw [trace_mul_comm Y X]
    push_cast
    field_simp
    ring
  · simp only [sprod]
    rw [add_comm (X * Y), trace_mul_comm X Y]
  · simp only [sprod]
    have ht : trace ((Z * X - X * Z) * Y) + trace (X * (Z * Y - Y * Z)) = 0 := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, trace_sub]
      rw [← Matrix.mul_assoc X Z Y, ← Matrix.mul_assoc X Y Z, trace_mul_cycle X Y Z]
      abel
    have ht2 : trace (X * (Z * Y - Y * Z)) = -trace ((Z * X - X * Z) * Y) := by
      linear_combination ht
    rw [ht2, mul_neg, neg_smul]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_add, Matrix.add_mul]
    noncomm_ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    let d : Fin (m + 2 + 1) → ℂ := fun i => if (i : ℕ) = 0 then 1 else if (i : ℕ) = 1 then -1 else 0
    refine ⟨diagonal d, diagonal d, ?_, ?_, ?_⟩
    · simp [trace, d, Fin.sum_univ_succ]
    · simp [trace, d, Fin.sum_univ_succ]
    · intro h
      have h2 := congrFun (congrFun h ⟨2, by omega⟩) ⟨2, by omega⟩
      simp [sprod, diagonal_mul_diagonal, trace, d, Fin.sum_univ_succ] at h2
      norm_num at h2
      norm_cast at h2
