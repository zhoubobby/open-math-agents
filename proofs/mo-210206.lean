import OMAStatements.S_mo_210206
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_210206.main := by
  refine ⟨fun d V _ _ b => ⟨b.constr ℝ (fun _ => (1 : ℝ)), fun i => by simp⟩, ?_⟩
  intro V _ _ r hr
  obtain ⟨v, hv⟩ : ∃ v, r v ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hr (LinearMap.ext fun u => by simpa using hcon u)
  have hw : r ((r v)⁻¹ • v) = 1 := by simp [hv]
  refine ⟨(r v)⁻¹ • v, hw, ?_⟩
  intro x
  refine ⟨⟨x - r x • ((r v)⁻¹ • v), ?_⟩, ?_, ?_⟩
  · rw [LinearMap.mem_ker, map_sub, map_smul, hw]
    simp
  · simp
  · rintro ⟨z, hz⟩ hx
    have hx' : x = z + r x • ((r v)⁻¹ • v) := hx
    apply Subtype.ext
    show z = x - r x • ((r v)⁻¹ • v)
    rw [eq_sub_iff_add_eq]
    exact hx'.symm
