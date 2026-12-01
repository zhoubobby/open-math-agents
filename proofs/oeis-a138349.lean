import OMAStatements.S_oeis_a138349
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a138349.main := by
  intro n
  constructor
  · unfold OMA.S_oeis_a138349.a
    have : ¬ ((2 * n + 1) % 2 = 0) := by omega
    simp [this]
  · unfold OMA.S_oeis_a138349.a
    have h1 : (2 * n) % 2 = 0 := by omega
    have h2 : (2 * n) / 2 = n := by omega
    rw [if_pos h1, h2, ← catalan_eq_centralBinom_div, ← catalan_eq_centralBinom_div,
      ← catalan_eq_centralBinom_div]
