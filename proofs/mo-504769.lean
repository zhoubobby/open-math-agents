import OMAStatements.S_mo_504769
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_504769.main := by
  intro G _ A B
  constructor
  · intro hinj
    rw [eq_bot_iff]
    intro g hg
    rw [Subgroup.mem_inf] at hg
    have h := @hinj (⟨g, hg.1⟩, ⟨g⁻¹, B.inv_mem hg.2⟩) (1, 1) (by simp)
    have h1 := congrArg (fun p : A × B => (p.1 : G)) h
    simpa using h1
  · intro hAB
    rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h
    have h' : (a1 : G) * (b1 : G) = (a2 : G) * (b2 : G) := h
    have hmem : (a2 : G)⁻¹ * (a1 : G) ∈ A ⊓ B := by
      refine Subgroup.mem_inf.mpr ⟨A.mul_mem (A.inv_mem a2.2) a1.2, ?_⟩
      have e : (a2 : G)⁻¹ * (a1 : G) = (b2 : G) * (b1 : G)⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h', mul_assoc, mul_inv_cancel, mul_one]
      rw [e]
      exact B.mul_mem b2.2 (B.inv_mem b1.2)
    rw [hAB, Subgroup.mem_bot] at hmem
    have ha : (a1 : G) = (a2 : G) := by
      have := inv_mul_eq_one.mp hmem
      exact this.symm
    have hb : (b1 : G) = (b2 : G) := by
      rw [ha] at h'
      exact mul_left_cancel h'
    exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
