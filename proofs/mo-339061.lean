import OMAStatements.S_mo_339061
import Mathlib

open MvPolynomial OMA.S_mo_339061 in
theorem OMA.solution : type_of% @OMA.S_mo_339061.main := by
  let φ : MvPolynomial ℕ ℤ →ₐ[ℤ] Polynomial ℤ := aeval (fun _ => Polynomial.X)
  have hDX : ∀ k, D (X k) = X (k + 1) := fun k => mkDerivation_X ℤ _ k
  have hφD : ∀ P : MvPolynomial ℕ ℤ, φ (D P) = Polynomial.X * Polynomial.derivative (φ P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
      have : D (C a) = 0 := by
        rw [← algebraMap_eq]; exact D.map_algebraMap a
      rw [this]
      simp [φ]
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, Polynomial.derivative_add]; ring
    | mul_X p k hp =>
      rw [Derivation.leibniz, hDX, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hp,
        map_mul, Polynomial.derivative_mul]
      simp [φ]
      ring
  have hT : ∀ n, φ (T^[n] (X 0)) = Polynomial.C (n.factorial : ℤ) * Polynomial.X ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp [φ]
    | succ n ih =>
      rw [Function.iterate_succ_apply', T, map_mul, hφD, ih]
      simp only [φ, aeval_X, Polynomial.derivative_C_mul_X_pow]
      rw [Nat.factorial_succ]
      push_cast
      simp only [map_mul, map_natCast]
      ring
  intro n
  have heval : ∀ P : MvPolynomial ℕ ℤ, eval (fun _ => (1 : ℤ)) P = Polynomial.eval 1 (φ P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add p q hp hq => rw [map_add, map_add, Polynomial.eval_add, hp, hq]
    | mul_X p k hp => rw [map_mul, map_mul, Polynomial.eval_mul, hp]; simp [φ]
  rw [heval, hT]
  simp
