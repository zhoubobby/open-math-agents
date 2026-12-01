import OMAStatements.S_mo_86151
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_86151.main := by
  constructor
  · intro B _ M mem
    rw [iSup_eq_bot]
    intro r
    apply le_bot_iff.mp
    refine le_trans (iInf_le _ r) ?_
    rw [himp_eq, himp_eq, compl_compl, sup_idem, sup_idem, compl_inf_self]
  · refine ⟨Unit, fun _ _ => 1 / 2, fun _ _ => ⟨by norm_num, by norm_num⟩, ?_⟩
    simp only [ciInf_const, ciSup_const]
    norm_num
