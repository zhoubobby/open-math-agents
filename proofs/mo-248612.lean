import OMAStatements.S_mo_248612
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_248612.main := by
  intro f c R h
  first
    | exact h.circleAverage_eq
    | exact InnerProductSpace.HarmonicOnNhd.circleAverage_eq h
    | exact HarmonicOnNhd.circleAverage_eq h
