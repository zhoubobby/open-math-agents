import OMAStatements.S_mo_356272
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_356272.main := by
  intro R M _ _ _ _ F D
  refine ⟨?_, ?_, ?_⟩
  · intro hinj I _ g
    obtain ⟨g', hg'⟩ := Module.Baer.of_injective hinj I g
    exact ⟨g', fun x => hg' x.1 x.2⟩
  · intro hF r hr y
    have hfg : (Submodule.span R {r} : Ideal R).FG := Submodule.fg_span_singleton r
    let e := LinearEquiv.toSpanNonzeroSingleton R R r hr
    obtain ⟨h, hh⟩ := hF (Submodule.span R {r}) hfg
      ((LinearMap.toSpanSingleton R M y).comp e.symm.toLinearMap)
    refine ⟨h 1, ?_⟩
    have hmem : r ∈ (Submodule.span R {r} : Ideal R) := Submodule.mem_span_singleton_self r
    have h1 := hh ⟨r, hmem⟩
    have he : e.symm ⟨r, hmem⟩ = 1 := by
      rw [LinearEquiv.symm_apply_eq]
      apply Subtype.ext
      simp [e]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he,
      LinearMap.toSpanSingleton_apply, one_smul] at h1
    show r • h 1 = y
    rw [← map_smul, smul_eq_mul, mul_one]
    exact h1
  · intro hpid hD
    apply Module.Baer.injective
    intro I g
    obtain ⟨a, rfl⟩ := (IsPrincipalIdealRing.principal I).principal
    by_cases ha : a = 0
    · subst ha
      refine ⟨0, fun x hx => ?_⟩
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hx
      have : (⟨s • (0 : R), hx⟩ : Submodule.span R {(0 : R)}) = 0 := by
        apply Subtype.ext
        simp
      rw [this, map_zero]
      simp
    · have hamem : a ∈ Submodule.span R {a} := Submodule.mem_span_singleton_self a
      obtain ⟨x, hx⟩ := hD a ha (g ⟨a, hamem⟩)
      refine ⟨LinearMap.toSpanSingleton R M x, fun z hz => ?_⟩
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hz
      have : (⟨s • a, hz⟩ : Submodule.span R {a}) = s • ⟨a, hamem⟩ := rfl
      rw [this, map_smul, LinearMap.toSpanSingleton_apply]
      simp only at hx
      rw [map_smul g, ← hx]
