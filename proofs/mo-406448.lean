import OMAStatements.S_mo_406448
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_406448.main := by
  intro s t hs ht
  exact Complex.Gamma_mul_Gamma_eq_betaIntegral hs ht
