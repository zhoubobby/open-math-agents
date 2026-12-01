import OMAStatements.S_mo_176179
import Mathlib

open OMA.S_mo_176179 in
theorem OMA.solution : type_of% @OMA.S_mo_176179.main := by
  -- Hom into a product
  have hprod : ∀ (K G H : Type) [Group K] [Group G] [Group H],
      Nat.card (K →* G × H) = Nat.card (K →* G) * Nat.card (K →* H) := by
    intro K G H _ _ _
    rw [← Nat.card_prod]
    apply Nat.card_congr
    exact { toFun := fun φ => ((MonoidHom.fst G H).comp φ, (MonoidHom.snd G H).comp φ)
            invFun := fun ψ => ψ.1.prod ψ.2
            left_inv := fun φ => by ext x <;> rfl
            right_inv := fun ψ => by ext x <;> rfl }
  -- representable values are positive
  have hpos : ∀ (f : FinGrpFun), IsRepresentable f → ∀ (G : Type) [Group G] [Finite G],
      0 < f G := by
    intro f ⟨K, _, hK⟩ G _ _
    obtain ⟨hfin, hf⟩ := hK G
    rw [hf]
    exact Nat.card_pos (α := K →* G)
  -- p-power for representable on cyclic p-groups
  have hrep_p : ∀ (f : FinGrpFun), IsRepresentable f → ∀ (p k : ℕ) [Fact p.Prime],
      ∃ l : ℕ, f (Multiplicative (ZMod (p ^ k))) = p ^ l := by
    intro f ⟨K, _, hK⟩ p k _
    obtain ⟨hfin, hf⟩ := hK (Multiplicative (ZMod (p ^ k)))
    rw [hf]
    have hpg : IsPGroup p (K →* Multiplicative (ZMod (p ^ k))) := by
      intro φ
      refine ⟨k, ?_⟩
      ext x
      simp only [MonoidHom.pow_apply, MonoidHom.one_apply]
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_one]
      exact ZMod.natCast_self _ ▸ (by
        rw [nsmul_eq_mul]
        simp)
    exact (IsPGroup.iff_card).mp hpg
  refine ⟨?_, ?_, ?_⟩
  · intro f ⟨f₁, f₂, h1, h2, hq⟩ p k _ _
    obtain ⟨a, ha⟩ := hrep_p f₁ h1 p k
    have hdvd : f (Multiplicative (ZMod (p ^ k))) ∣ p ^ a := by
      rw [← ha, ← hq]; exact dvd_mul_right _ _
    obtain ⟨l, -, hl⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hdvd
    exact ⟨l, hl⟩
  · intro f ⟨K, _, hK⟩ G H _ _ _ _ i hi
    obtain ⟨hG, hfG⟩ := hK G
    obtain ⟨hH, hfH⟩ := hK H
    rw [hfG, hfH]
    exact Nat.card_le_card_of_injective (fun φ => i.comp φ) (fun φ ψ h => by
      ext x
      exact hi (DFunLike.congr_fun h x))
  · intro f ⟨f₁, f₂, h1, h2, hq⟩ G H _ _ _ _
    have m1 : f₁ (G × H) = f₁ G * f₁ H := by
      obtain ⟨K, _, hK⟩ := h1
      rw [(hK (G × H)).2, (hK G).2, (hK H).2, hprod]
    have m2 : f₂ (G × H) = f₂ G * f₂ H := by
      obtain ⟨K, _, hK⟩ := h2
      rw [(hK (G × H)).2, (hK G).2, (hK H).2, hprod]
    have e := hq (G × H)
    rw [m1, m2, ← hq G, ← hq H] at e
    have hG := hpos f₂ h2 G
    have hH := hpos f₂ h2 H
    have : f (G × H) * (f₂ G * f₂ H) = (f G * f H) * (f₂ G * f₂ H) := by rw [e]; ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hG hH) this
