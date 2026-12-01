import OMAStatements.S_mo_409060
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_409060.main := by
  first
  | exact ⟨⟨grpTypeEquivalenceGrp, Iso.refl _⟩⟩
  | exact ⟨⟨grpTypeEquivalenceGrp, NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)⟩⟩
