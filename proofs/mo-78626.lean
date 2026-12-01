import OMAStatements.S_mo_78626
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_78626.main := by
  refine ⟨?_, by norm_num, by decide⟩
  intro p hp hprime
  interval_cases p <;>
    first
      | (exfalso; revert hprime; norm_num; done)
      | decide
