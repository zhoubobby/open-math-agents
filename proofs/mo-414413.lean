import OMAStatements.S_mo_414413
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_414413.main := by
  intro G _ H
  constructor
  · intro h g hg x
    by_cases hx : x ∈ H
    · left; exact hx
    · right
      have hab : (QuotientGroup.mk 1 : G ⧸ H) ≠ QuotientGroup.mk g := by
        intro e; rw [QuotientGroup.eq] at e; simp at e; exact hg e
      have hcd : (QuotientGroup.mk 1 : G ⧸ H) ≠ QuotientGroup.mk x := by
        intro e; rw [QuotientGroup.eq] at e; simp at e; exact hx e
      obtain ⟨k, hk1, hk2⟩ := h _ _ _ _ hab hcd
      rw [MulAction.Quotient.smul_mk, QuotientGroup.eq] at hk1 hk2
      simp only [mul_one] at hk1
      refine ⟨k, by simpa using hk1, (k * g)⁻¹ * x, hk2, by group⟩
  · intro h a b c d hab hcd
    induction a using QuotientGroup.induction_on with | H α => ?_
    induction b using QuotientGroup.induction_on with | H β => ?_
    induction c using QuotientGroup.induction_on with | H γ => ?_
    induction d using QuotientGroup.induction_on with | H δ => ?_
    have hb : α⁻¹ * β ∉ H := by
      intro e; apply hab; rw [QuotientGroup.eq]; exact e
    have hd : γ⁻¹ * δ ∉ H := by
      intro e; apply hcd; rw [QuotientGroup.eq]; exact e
    rcases h (α⁻¹ * β) hb (γ⁻¹ * δ) with h1 | ⟨h₁, hh₁, h₂, hh₂, e⟩
    · exact absurd h1 hd
    refine ⟨γ * h₁ * α⁻¹, ?_, ?_⟩
    · rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
      simpa [mul_assoc] using H.inv_mem hh₁
    · rw [MulAction.Quotient.smul_mk, QuotientGroup.eq, smul_eq_mul]
      have : (γ * h₁ * α⁻¹ * β)⁻¹ * δ = h₂ := by
        have e2 : δ = γ * (h₁ * (α⁻¹ * β) * h₂) := by rw [← e]; group
        rw [e2]; group
      rw [this]; exact hh₂
