import OMAStatements.S_mo_60164
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_60164.main := by
  intro f hf hm
  have h0 := hm (Set.left_mem_Icc.mpr zero_le_one)
  have h1 := hm (Set.right_mem_Icc.mpr zero_le_one)
  have hg : ContinuousOn (fun x => f x - x) (Set.Icc (0 : ℝ) 1) := hf.sub continuousOn_id
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' zero_le_one hg
    (show (0 : ℝ) ∈ Set.Icc ((fun x => f x - x) 1) ((fun x => f x - x) 0) from
      ⟨by simpa using h1.2, by simpa using h0.1⟩)
  exact ⟨c, hc, sub_eq_zero.mp hfc⟩
