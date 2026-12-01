import OMAStatements.S_mo_415945
import Mathlib

open NumberField NumberField.InfinitePlace in
theorem OMA.solution : type_of% @OMA.S_mo_415945.main := by
  intro L _ _ _ hodd
  refine ⟨fun w => ?_⟩
  by_contra hw
  have hc : w.IsComplex := not_isReal_iff_isComplex.mp hw
  have hnu : ¬ IsUnramified ℚ w := by
    rw [not_isUnramified_iff]
    exact ⟨hc, IsTotallyReal.isReal _⟩
  have heven := even_nat_card_aut_of_not_isUnramified hnu
  exact (Nat.not_even_iff_odd.mpr hodd) heven
