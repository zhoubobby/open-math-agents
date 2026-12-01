import OMAStatements.S_mo_249370
import Mathlib

open unitInterval in
theorem OMA.solution : type_of% @OMA.S_mo_249370.main := by
  rintro ⟨F, hup, hinf, hbot, hprime⟩
  set a := sInf F with ha
  have haF : a ∈ F := hinf F le_rfl
  have ha0 : a ≠ ⊥ := fun h => hbot (h ▸ haF)
  have hsup : sSup (Set.Iio a) = a :=
    sSup_Iio_eq_self_iff_isSuccPrelimit.mpr (Order.IsSuccPrelimit.of_dense a)
  have hmem : sSup (Set.Iio a) ∈ F := by rw [hsup]; exact haF
  obtain ⟨s, hs, hsF⟩ := hprime (Set.Iio a) hmem
  exact absurd (sInf_le hsF) (not_le.mpr hs)
