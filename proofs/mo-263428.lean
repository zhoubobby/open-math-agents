import OMAStatements.S_mo_263428
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_263428.main := by
  have h := Stirling.tendsto_stirlingSeq_sqrt_pi
  first
    | exact h
    | (unfold Stirling.stirlingSeq at h; exact h)
    | simpa [Stirling.stirlingSeq] using h
