import OMAStatements.S_mo_302718
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_302718.main := by
  intro R _ n A X
  simp [fromBlocks_transpose, fromBlocks_multiply]
