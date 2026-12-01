import OMAStatements.S_mo_402900
import Mathlib

open OMA.S_mo_402900 in
theorem OMA.solution : type_of% @OMA.S_mo_402900.main := by
  intro m hm h
  have key : ∀ s ∈ offsets, ∀ q, 2 ≤ q → q ≤ 7 → (m + s) % q = 0 → False := by
    intro s hs q hq2 hq7 hmod
    have hp := h s hs
    have hs1 : 1 ≤ s := by
      simp only [offsets, Finset.mem_insert, Finset.mem_singleton] at hs
      omega
    have hd : q ∣ m + s := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd q hd with e | e <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hc
    exact key 1 (by decide) 2 (by norm_num) (by norm_num) (by omega)
  · by_contra hc
    rcases (show m % 3 = 0 ∨ m % 3 = 2 by omega) with h3 | h3
    · exact key 33 (by decide) 3 (by norm_num) (by norm_num) (by omega)
    · exact key 1 (by decide) 3 (by norm_num) (by norm_num) (by omega)
  · by_contra hc
    rcases (show m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 4 by omega) with h5 | h5 | h5 | h5
    · exact key 235 (by decide) 5 (by norm_num) (by norm_num) (by omega)
    · exact key 39 (by decide) 5 (by norm_num) (by norm_num) (by omega)
    · exact key 33 (by decide) 5 (by norm_num) (by norm_num) (by omega)
    · exact key 1 (by decide) 5 (by norm_num) (by norm_num) (by omega)
  · by_contra hc
    rcases (show m % 7 = 0 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4 ∨ m % 7 = 5 ∨ m % 7 = 6 by omega)
      with h7 | h7 | h7 | h7 | h7 | h7
    · exact key 63 (by decide) 7 (by norm_num) (by norm_num) (by omega)
    · exact key 33 (by decide) 7 (by norm_num) (by norm_num) (by omega)
    · exact key 39 (by decide) 7 (by norm_num) (by norm_num) (by omega)
    · exact key 31 (by decide) 7 (by norm_num) (by norm_num) (by omega)
    · exact key 219 (by decide) 7 (by norm_num) (by norm_num) (by omega)
    · exact key 1 (by decide) 7 (by norm_num) (by norm_num) (by omega)
