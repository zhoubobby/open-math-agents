import OMAStatements.S_mo_498818
import Mathlib

open OMA.S_mo_498818

theorem OMA.solution : type_of% @OMA.S_mo_498818.main := by
  intro G _ _ p hp a b c
  have := Fact.mk hp
  have key : ∀ H K : Subgroup G, K.Normal →
      padicValNat p (Nat.card (H ⊔ K : Subgroup G)) ≤
        padicValNat p (Nat.card H) + padicValNat p (Nat.card K) := by
    intro H K hK
    have e1 : Nat.card K * K.relIndex (H ⊔ K) = Nat.card (H ⊔ K : Subgroup G) := by
      have := Subgroup.relIndex_mul_relIndex (⊥ : Subgroup G) K (H ⊔ K) bot_le le_sup_right
      rwa [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left] at this
    rw [Subgroup.relIndex_sup_right] at e1
    have hdvd : Nat.card (H ⊔ K : Subgroup G) ∣ Nat.card H * Nat.card K := by
      rw [← e1, mul_comm (Nat.card H)]
      exact mul_dvd_mul_left _ (Subgroup.relIndex_dvd_card K H)
    have hH : Nat.card H ≠ 0 := Nat.card_pos.ne'
    have hK : Nat.card K ≠ 0 := Nat.card_pos.ne'
    have hS : Nat.card (H ⊔ K : Subgroup G) ≠ 0 := Nat.card_pos.ne'
    rw [← padicValNat.mul hH hK]
    exact (padicValNat_dvd_iff_le (mul_ne_zero hH hK)).mp
      (dvd_trans pow_padicValNat_dvd hdvd)
  have gen : ∀ (S1 S2 S3 : Set ℕ∞), (∀ k1 ∈ S1, ∀ k2 ∈ S2, ∃ k ∈ S3, k ≤ k1 + k2) →
      sInf S3 ≤ sInf S1 + sInf S2 := by
    intro S1 S2 S3 h
    rcases S1.eq_empty_or_nonempty with h1 | h1
    · rw [h1, sInf_empty, top_add]; exact le_top
    rcases S2.eq_empty_or_nonempty with h2 | h2
    · rw [h2, sInf_empty, add_top]; exact le_top
    obtain ⟨k, hk, hle⟩ := h _ (csInf_mem h1) _ (csInf_mem h2)
    exact le_trans (sInf_le hk) hle
  constructor
  · apply gen
    rintro _ ⟨H1, hn1, ⟨h1, hh1, e1⟩, rfl⟩ _ ⟨H2, hn2, ⟨h2, hh2, e2⟩, rfl⟩
    refine ⟨_, ⟨H1 ⊔ H2, inferInstance, ⟨h1 * h2,
      Subgroup.mul_mem _ (Subgroup.mem_sup_left hh1) (Subgroup.mem_sup_right hh2), ?_⟩, rfl⟩, ?_⟩
    · rw [← e2, ← e1]; group
    · exact_mod_cast key H1 H2 hn2
  · apply gen
    rintro _ ⟨H1, hn1, hm1, rfl⟩ _ ⟨H2, hn2, hm2, rfl⟩
    refine ⟨_, ⟨H1 ⊔ H2, inferInstance, ?_, rfl⟩, ?_⟩
    · have : a * c⁻¹ = (a * b⁻¹) * (b * c⁻¹) := by group
      rw [this]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hm1) (Subgroup.mem_sup_right hm2)
    · exact_mod_cast key H1 H2 hn2
