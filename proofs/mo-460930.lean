import OMAStatements.S_mo_460930
import Mathlib

open CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460930.main) := by
  rintro ⟨G, ⟨e⟩⟩
  have x : G.obj Empty := e.inv.app Empty (0 : Multiset Empty)
  exact (G.ε.app Empty x).elim
