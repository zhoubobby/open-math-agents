import OMAStatements.S_mo_119255
import Mathlib

open OMA.S_mo_119255 in
theorem OMA.solution : type_of% @OMA.S_mo_119255.main := by
  intro G H _ _ hne ⟨f, hf⟩ ⟨g, hg⟩ ⟨i, hi⟩ ⟨j, hj⟩
  have hne' : IsEmpty (H ≃* G) := ⟨fun e => hne.false e.symm⟩
  refine ⟨fun hH => ?_, fun hC => ?_, fun hH => ?_, fun hC => ?_⟩
  · have hinj : Function.Injective (g.comp f) := hH _ (hg.comp hf)
    have hfi : Function.Injective f := Function.Injective.of_comp hinj
    exact hne.false (MulEquiv.ofBijective f ⟨hfi, hf⟩)
  · have hsurj : Function.Surjective (j.comp i) := hC _ (hj.comp hi)
    have hjs : Function.Surjective j := Function.Surjective.of_comp hsurj
    exact hne'.false (MulEquiv.ofBijective j ⟨hj, hjs⟩)
  · have hinj : Function.Injective (f.comp g) := hH _ (hf.comp hg)
    have hgi : Function.Injective g := Function.Injective.of_comp hinj
    exact hne'.false (MulEquiv.ofBijective g ⟨hgi, hg⟩)
  · have hsurj : Function.Surjective (i.comp j) := hC _ (hi.comp hj)
    have his : Function.Surjective i := Function.Surjective.of_comp hsurj
    exact hne.false (MulEquiv.ofBijective i ⟨hi, his⟩)
