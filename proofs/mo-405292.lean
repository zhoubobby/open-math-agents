import OMAStatements.S_mo_405292
import Mathlib

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_405292.main := by
  intro p _
  let φ : ℕ → (MvPolynomial (Fin 2) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin 2) (ZMod p)) := fun n =>
    aeval (fun i : Fin 2 => if i = 0 then (X 0 : MvPolynomial (Fin 2) (ZMod p)) else X 1 + X 0 ^ n)
  let ψ : ℕ → (MvPolynomial (Fin 2) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin 2) (ZMod p)) := fun n =>
    aeval (fun i : Fin 2 => if i = 0 then (X 0 : MvPolynomial (Fin 2) (ZMod p)) else X 1 - X 0 ^ n)
  have h1 : ∀ n, (φ n).comp (ψ n) = AlgHom.id (ZMod p) (MvPolynomial (Fin 2) (ZMod p)) := by
    intro n
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [φ, ψ, aeval_X]
  have h2 : ∀ n, (ψ n).comp (φ n) = AlgHom.id (ZMod p) (MvPolynomial (Fin 2) (ZMod p)) := by
    intro n
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [φ, ψ, aeval_X]
  let e : ℕ → (MvPolynomial (Fin 2) (ZMod p) ≃ₐ[ZMod p] MvPolynomial (Fin 2) (ZMod p)) := fun n => AlgEquiv.ofAlgHom (φ n) (ψ n) (h1 n) (h2 n)
  have hinj : Function.Injective e := by
    intro m n h
    have := congrArg (fun f : MvPolynomial (Fin 2) (ZMod p) ≃ₐ[ZMod p] MvPolynomial (Fin 2) (ZMod p) => f (X 1)) h
    simp only [e, AlgEquiv.ofAlgHom_apply, φ, aeval_X] at this
    simp only [show (1 : Fin 2) ≠ 0 by decide, if_false, add_right_inj] at this
    have := congrArg totalDegree this
    simpa [totalDegree_X_pow] using this
  exact Infinite.of_injective e hinj
