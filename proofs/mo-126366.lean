import OMAStatements.S_mo_126366
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_126366.main := by
  intro p a hp h
  have hc : Nat.Coprime a p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr h).symm
  have h2 := Nat.ModEq.pow_totient hc
  rwa [Nat.totient_prime hp] at h2
