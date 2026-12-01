import OMAStatements.S_mo_339869
import Mathlib

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_339869.main := by
  intro k _ p hp _ F
  have hinj : Function.Injective (algebraMap k (DualNumber k)) := by
    intro a b h
    exact TrivSqZeroExt.inl_injective h
  have : CharP (DualNumber k) p := charP_of_injective_algebraMap hinj p
  have hp2 : 2 ≤ p := hp.out.two_le
  set e : MvPolynomial (Fin 3) (DualNumber k) := C DualNumber.eps with he
  have he2 : e * e = 0 := by rw [he, ← C_mul, DualNumber.eps_mul_eps, C_0]
  have hep : e ^ p = 0 := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
    rw [pow_add, sq, he2, mul_zero]
  have key : ∀ a b : MvPolynomial (Fin 3) (DualNumber k), (a + e * b) ^ p = a ^ p := by
    intro a b
    rw [add_pow_char, mul_pow, hep, zero_mul, add_zero]
  have hF : ∀ a b, F a b = a + b + e * a * b ^ p := fun a b => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hF, hF, hF, hF]
    have h1 : (X 1 + X 2 + e * X 1 * X 2 ^ p) ^ p = (X 1 : MvPolynomial (Fin 3) (DualNumber k)) ^ p +
        X 2 ^ p := by
      rw [show (X 1 + X 2 + e * X 1 * X 2 ^ p : MvPolynomial (Fin 3) (DualNumber k)) =
          (X 1 + X 2) + e * (X 1 * X 2 ^ p) by ring, key, add_pow_char]
    rw [h1]
    linear_combination ((X 0 : MvPolynomial (Fin 3) (DualNumber k)) * X 1 ^ p * X 2 ^ p) * he2
  · rw [hF, zero_pow (by omega)]; ring
  · rw [hF]; ring
  · rw [hF, hF]
    intro h
    have h' : e * X 0 * X 1 ^ p = e * X 1 * X 0 ^ p := by linear_combination h
    set m : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 p with hm
    have c1 : coeff m (e * X 0 * X 1 ^ p : MvPolynomial (Fin 3) (DualNumber k)) = DualNumber.eps := by
      rw [he, X_pow_eq_monomial, X, mul_assoc, monomial_mul, C_mul_monomial, coeff_monomial,
        if_pos (by rw [hm]), one_mul, mul_one]
    have c2 : coeff m (e * X 1 * X 0 ^ p : MvPolynomial (Fin 3) (DualNumber k)) = 0 := by
      rw [he, X_pow_eq_monomial, X, mul_assoc, monomial_mul, C_mul_monomial, coeff_monomial,
        if_neg]
      intro heq
      have := congrArg (fun f : Fin 3 →₀ ℕ => f 1) heq
      simp [hm] at this
      omega
    rw [h', c2] at c1
    have := congrArg TrivSqZeroExt.snd c1
    simp at this
