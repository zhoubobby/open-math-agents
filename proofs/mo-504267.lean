import OMAStatements.S_mo_504267
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_504267.main := by
  have hdeg : ∀ p : ℕ, [Fact p.Prime] → (X ^ 2 + 1 : (ZMod p)[X]).natDegree = 2 := by
    intro p _
    rw [← C_1, natDegree_X_pow_add_C]
  refine ⟨?_, ?_⟩
  · refine Set.Infinite.mono ?_ (Nat.infinite_setOfPred_prime_and_eq_mod (q := 4) (a := 1) isUnit_one)
    rintro p ⟨hp, hp1⟩
    refine ⟨hp, fun hirr => ?_⟩
    have := Fact.mk hp
    have hp4 : p % 4 ≠ 3 := by
      intro h
      have h1 : p % 4 = 1 % 4 := (ZMod.natCast_eq_natCast_iff' p 1 4).mp (by rw [hp1, Nat.cast_one])
      omega
    obtain ⟨x, hx⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr hp4
    have hroot : IsRoot (X ^ 2 + 1 : (ZMod p)[X]) x := by
      simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one]
      linear_combination -hx
    have h3 := natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root hirr hroot)
    rw [hdeg p] at h3
    exact absurd h3 (by norm_num)
  · refine Set.Infinite.mono ?_ (Nat.infinite_setOfPred_prime_and_eq_mod (q := 4) (a := 3)
      (isUnit_iff_exists_inv.mpr ⟨3, by decide⟩))
    rintro p ⟨hp, hp3⟩
    refine ⟨hp, ?_⟩
    have := Fact.mk hp
    have hp4 : p % 4 = 3 := by
      have h1 : p % 4 = 3 % 4 := (ZMod.natCast_eq_natCast_iff' p 3 4).mp (by rw [hp3]; decide)
      omega
    rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [hdeg p]) (by rw [hdeg p]; norm_num)]
    refine Multiset.eq_zero_of_forall_notMem (fun x hx => ?_)
    rw [mem_roots (by rintro h; have := hdeg p; rw [h] at this; simp at this)] at hx
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one] at hx
    have hsq : IsSquare (-1 : ZMod p) := ⟨x, by linear_combination -hx⟩
    exact ZMod.exists_sq_eq_neg_one_iff.mp hsq hp4
