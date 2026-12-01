import OMAStatements.S_mo_439336
import Mathlib

open OMA.S_mo_439336

theorem OMA.solution : type_of% @OMA.S_mo_439336.main := by
  intro V V' _ _ G H
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨f, hf⟩ W _ F
    haveI : Finite (F →g H) :=
      Finite.of_injective (fun φ : F →g H => (φ : W → V')) DFunLike.coe_injective
    apply Nat.card_le_card_of_injective (fun φ : F →g G => f.comp φ)
    intro φ₁ φ₂ h
    ext x
    have := congrArg (fun ψ : F →g H => ψ x) h
    exact hf this
  · intro h
    haveI : Finite (G →g G) :=
      Finite.of_injective (fun φ : G →g G => (φ : V → V)) DFunLike.coe_injective
    have h1 : 0 < Nat.card (G →g G) := Nat.card_pos (α := G →g G)
    have := h V G
    exact (Nat.card_pos_iff.mp (lt_of_lt_of_le h1 this)).1
  · refine ⟨⊥, ⊥, ⟨⟨fun _ => 0, fun {a b} hab => absurd hab (by simp)⟩⟩, fun h => ?_⟩
    have hc := h (Fin 1) ⊥
    have e : ∀ (n : ℕ), ((⊥ : SimpleGraph (Fin 1)) →g (⊥ : SimpleGraph (Fin n))) ≃ (Fin 1 → Fin n) :=
      fun n => { toFun := fun φ => φ
                 invFun := fun g => ⟨g, fun {a b} hab => absurd hab (by simp)⟩
                 left_inv := fun φ => rfl
                 right_inv := fun g => rfl }
    rw [Nat.card_congr (e 2), Nat.card_congr (e 1)] at hc
    simp at hc
