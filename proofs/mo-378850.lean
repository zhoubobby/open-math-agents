import OMAStatements.S_mo_378850
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_378850.main := by
  intro X _ _ f hf hd
  exact dense_iInter_of_isOpen_nat hf hd
