import OMAStatements.S_mo_452674
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_452674.main := by
  first
    | exact Real.tendsto_prod_pi_div_two
    | exact Real.Wallis.tendsto_W_nhds_pi_div_two
    | (have h := Real.Wallis.tendsto_W_nhds_pi_div_two
       simpa [Real.Wallis.W] using h)
