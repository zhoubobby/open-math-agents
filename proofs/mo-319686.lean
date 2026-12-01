import OMAStatements.S_mo_319686
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_319686.main := by
  intro S hS q hq hdvd hmem
  have h1 : q ∣ ∏ p ∈ S, p := Finset.dvd_prod_of_mem (fun p => p) hmem
  have h2 : q ∣ 1 := (Nat.dvd_add_left h1).mp hdvd
  exact hq.one_lt.ne' (Nat.dvd_one.mp h2)
