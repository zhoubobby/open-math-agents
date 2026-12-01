import OMAStatements.S_mo_439386
import Mathlib

open OMA.S_mo_439386 in
theorem OMA.solution : type_of% @OMA.S_mo_439386.main := by
  intro G _ H hTI x hx hx1 g hg
  rw [Subgroup.mem_centralizer_iff] at hg
  have hgx : g * x * g⁻¹ = x := by
    have := hg x (Set.mem_singleton x)
    rw [← this]; group
  have hmem : ∀ h, h ∈ H → g * h * g⁻¹ ∈ conjSub g H := by
    intro h hh
    exact Subgroup.mem_map.mpr ⟨h, hh, by simp [MulAut.conj_apply]⟩
  have hxc : x ∈ conjSub g H := by
    have := hmem x hx
    rwa [hgx] at this
  have heq : conjSub g H = H := by
    rcases hTI g with h | h
    · exfalso
      have : x ∈ H ⊓ conjSub g H := ⟨hx, hxc⟩
      rw [h, Subgroup.mem_bot] at this
      exact hx1 this
    · exact h
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    have := hmem h hh
    rwa [heq] at this
  · intro hh
    rw [← heq] at hh
    obtain ⟨y, hy, hyh⟩ := Subgroup.mem_map.mp hh
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hyh
    have : y = h := by
      have := congrArg (fun t => g⁻¹ * t * g) hyh
      simpa [mul_assoc] using this
    rwa [← this]
