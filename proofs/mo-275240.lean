import OMAStatements.S_mo_275240
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_275240.main := by
  intro V G
  refine ⟨fun v p => by simp, ?_⟩
  intro hcol v p
  obtain ⟨c⟩ := hcol
  have hev : Even p.length :=
    ((G.recolorOfEquiv finTwoEquiv c).even_length_iff_congr p).mpr Iff.rfl
  rw [List.map_const', List.prod_replicate, SimpleGraph.Walk.length_edges]
  exact hev.neg_one_pow
