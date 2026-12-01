import OMAStatements.S_mo_489476
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_489476.main := by
  refine ⟨by ring, ?_⟩
  have key : ∀ n : ℕ, ∀ P : ℝ[X], P.natDegree = n → P ≠ 0 →
      ∃ L : List (ℝ × ℝ × ℕ), L.length ≤ (n + 2) / 2 ∧
        P = (L.map (fun t => C t.1 * (X - C t.2.1) ^ t.2.2)).sum := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro P hn hP0
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · refine ⟨[(P.coeff 0, 0, 0)], by simp, ?_⟩
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero, mul_one,
          add_zero]
        exact eq_C_of_natDegree_eq_zero (hn ▸ h0 ▸ rfl)
      · set a := P.leadingCoeff with ha
        have ha0 : a ≠ 0 := leadingCoeff_ne_zero.mpr hP0
        set c := P.coeff (n - 1)
        set h : ℝ := -c / (n * a) with hh
        set Q := P - C a * (X - C h) ^ n with hQ
        have hcoeff : ∀ k, n - 1 ≤ k → Q.coeff k = 0 := by
          intro k hk
          have hXC : (X - C h : ℝ[X]) = X + C (-h) := by rw [map_neg, sub_eq_add_neg]
          rw [hQ, coeff_sub, coeff_C_mul, hXC, coeff_X_add_C_pow]
          rcases lt_trichotomy k n with hlt | heq | hgt
          · have hk1 : k = n - 1 := by omega
            subst hk1
            rw [show n - (n - 1) = 1 by omega, pow_one, Nat.choose_symm (by omega : 1 ≤ n),
              Nat.choose_one_right]
            have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
            rw [hh]
            field_simp
            ring
          · subst heq
            rw [Nat.sub_self, pow_zero, Nat.choose_self, one_mul, Nat.cast_one, mul_one,
              ← hn, coeff_natDegree]
            try ring
          · rw [coeff_eq_zero_of_natDegree_lt (by omega), Nat.choose_eq_zero_of_lt hgt]
            simp
        by_cases hQ0 : Q = 0
        · refine ⟨[(a, h, n)], by simp, ?_⟩
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          rw [hQ, sub_eq_zero] at hQ0
          exact hQ0
        · have hn2 : 2 ≤ n := by
            by_contra hlt
            apply hQ0
            ext k
            rw [coeff_zero]
            exact hcoeff k (by omega)
          have hdeg : Q.natDegree ≤ n - 2 := by
            rw [natDegree_le_iff_coeff_eq_zero]
            intro N hN
            exact hcoeff N (by omega)
          obtain ⟨L, hL, hLs⟩ := ih Q.natDegree (by omega) Q rfl hQ0
          refine ⟨(a, h, n) :: L, ?_, ?_⟩
          · simp only [List.length_cons]
            have : (Q.natDegree + 2) / 2 ≤ n / 2 := Nat.div_le_div_right (by omega)
            omega
          · simp only [List.map_cons, List.sum_cons]
            rw [← hLs, hQ]
            ring
  intro P
  by_cases hP : P = 0
  · exact ⟨[], by simp, by simp [hP]⟩
  · exact key P.natDegree P rfl hP
