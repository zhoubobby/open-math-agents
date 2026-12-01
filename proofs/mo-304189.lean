import OMAStatements.S_mo_304189
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_304189.main := by
  intro k _
  constructor
  · rw [eq_top_iff, ← RatFunc.adjoin_X, IntermediateField.adjoin_simple_le_iff]
    have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
    have e : (RatFunc.X : RatFunc k) =
        RatFunc.X ^ 3 / ((RatFunc.X ^ 6 + RatFunc.X ^ 2) - (RatFunc.X ^ 3) ^ 2) := by
      field_simp
      ring
    have hmem : (RatFunc.X : RatFunc k) ^ 3 / ((RatFunc.X ^ 6 + RatFunc.X ^ 2) - (RatFunc.X ^ 3) ^ 2) ∈
        IntermediateField.adjoin k {(RatFunc.X ^ 6 + RatFunc.X ^ 2 : RatFunc k), (RatFunc.X ^ 3 : RatFunc k)} := by
      apply div_mem
      · exact IntermediateField.subset_adjoin _ _ (by simp)
      · apply sub_mem
        · exact IntermediateField.subset_adjoin _ _ (by simp)
        · exact pow_mem (IntermediateField.subset_adjoin _ _ (by simp)) 2
    rwa [← e] at hmem
  · intro h
    let S : Subalgebra k (Polynomial k) :=
      { carrier := {p | p.coeff 1 = 0}
        mul_mem' := by
          intro p q hp hq
          simp only [Set.mem_setOf_eq] at hp hq ⊢
          rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ]
          simp [hp, hq]
        add_mem' := by
          intro p q hp hq
          simp only [Set.mem_setOf_eq] at hp hq ⊢
          rw [Polynomial.coeff_add, hp, hq, add_zero]
        algebraMap_mem' := by
          intro r
          simp [Polynomial.coeff_C] }
    have hle : Algebra.adjoin k {(Polynomial.X ^ 6 + Polynomial.X ^ 2 : Polynomial k),
        (Polynomial.X ^ 3 : Polynomial k)} ≤ S := by
      rw [Algebra.adjoin_le_iff]
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · show (Polynomial.X ^ 6 + Polynomial.X ^ 2 : Polynomial k).coeff 1 = 0
        simp [Polynomial.coeff_X_pow]
      · show (Polynomial.X ^ 3 : Polynomial k).coeff 1 = 0
        simp [Polynomial.coeff_X_pow]
    have hX : (Polynomial.X : Polynomial k) ∈ S := hle (h ▸ Algebra.mem_top)
    have : (Polynomial.X : Polynomial k).coeff 1 = 0 := hX
    simp at this
