import OMAStatements.S_mo_442121
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_442121.main := by
  intro K _ A _ _ _ _
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  have hfin : ∀ m : MaximalSpectrum A, Finite (A →ₐ[K] A ⧸ m.asIdeal) := by
    intro m
    have := m.isMaximal
    infer_instance
  let F : (A ≃ₐ[K] A) → ∀ m : MaximalSpectrum A, A →ₐ[K] A ⧸ m.asIdeal :=
    fun φ m => (Ideal.Quotient.mkₐ K m.asIdeal).comp φ.toAlgHom
  have hF : Function.Injective F := by
    intro φ ψ h
    ext x
    apply (IsArtinianRing.equivPi A).injective
    funext m
    have h1 := congrArg (fun f => f m x) h
    simpa [F, IsArtinianRing.equivPi_apply] using h1
  exact Finite.of_injective F hF
