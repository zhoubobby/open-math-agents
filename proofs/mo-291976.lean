import OMAStatements.S_mo_291976
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_291976.main := by
  intro f g s e hf hg hs hfin hfg he
  exact tendstoUniformlyOn_of_ae_tendsto hf hg hs hfin hfg he
