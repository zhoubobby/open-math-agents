import OMAStatements.S_oeis_a019952
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a019952.main) := by
  rintro ⟨a, b, _, _, ha1, hb1, _, _, _, _, _, _, _, _, _, hs, _⟩
  have h := hs 1 le_rfl
  rw [ha1, hb1] at h
  have h2 : OMA.S_oeis_a019952.digit 1 < 10 := by
    unfold OMA.S_oeis_a019952.digit
    exact Nat.mod_lt _ (by norm_num)
  omega
