import OMAStatements.S_mo_515546
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_515546.main := by
  intro n k hk
  rw [Finset.mem_Icc] at hk
  constructor
  · have hd : k ∣ Nat.factorial n + k :=
      (Nat.dvd_add_self_right).mpr (Nat.dvd_factorial (by omega) hk.2)
    have hpos := Nat.factorial_pos n
    exact Nat.not_prime_of_dvd_of_lt hd hk.1 (by omega)
  · obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
    have hpk' : p ≤ k := Nat.le_of_dvd (by omega) hpk
    have hdp : p ∣ primorial n := by
      unfold primorial
      exact Finset.dvd_prod_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)
    have hpos : 0 < primorial n := primorial_pos n
    exact Nat.not_prime_of_dvd_of_lt ((Nat.dvd_add_right hdp).mpr hpk) hp.two_le (by omega)
