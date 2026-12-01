import OMAStatements.S_mo_352521
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_352521.main := by
  intro V _ _ G _ hcard ⟨v, hv⟩ hconn
  obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
  obtain ⟨p⟩ := hconn.preconnected v w
  cases p with
  | nil => exact hw rfl
  | cons h _ =>
    have : 0 < G.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨_, (SimpleGraph.mem_neighborFinset _ _ _).mpr h⟩
    omega
