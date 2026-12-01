import OMAStatements.S_mo_1265
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_1265.main := by
  rintro k hk ⟨m, hm⟩
  rcases Nat.lt_or_ge m (2 * k + 2) with h | h
  · have h2 : m ≤ 2 * k + 1 := by omega
    nlinarith
  · nlinarith
