import OMAStatements.S_mo_361019
import Mathlib

open MvPolynomial OMA.S_mo_361019 in
theorem OMA.solution : type_of% @OMA.S_mo_361019.main := by
  intro R _ a b
  refine ⟨_, _, rfl, rfl, ?_⟩
  simp only [jacobian, map_add, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, pderiv_C,
    smul_eq_mul, Pi.single_apply]
  simp
  ring
