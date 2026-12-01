import OMAStatements.S_mo_434486
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_434486.main := by
  intro f hf hf' h
  first
    | exact convexOn_univ_of_deriv2_nonneg hf hf' h
    | exact convexOn_of_deriv2_nonneg' convex_univ hf.differentiableOn hf'.differentiableOn (fun x _ => h x)
