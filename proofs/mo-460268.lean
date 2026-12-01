import OMAStatements.S_mo_460268
import Mathlib

open OMA.S_mo_460268 SemidirectProduct
open scoped commutatorElement

theorem OMA.solution : type_of% @OMA.S_mo_460268.main := by
  intro k G V _ _ _ _ ρ g φ D
  refine ⟨fun v => ?_, ?_, fun v => ?_⟩
  · rw [commutatorElement_def]
    have h1 : inr (φ := φ) g * inl (Multiplicative.ofAdd v) * (inr g)⁻¹ =
        inl (φ g (Multiplicative.ofAdd v)) := by
      rw [inl_aut, ← map_inv]
    rw [h1, ← map_inv, ← map_mul]
    congr 1
    change Multiplicative.ofAdd (ρ g v) * (Multiplicative.ofAdd v)⁻¹ = _
    rw [← ofAdd_neg, ← ofAdd_add, sub_eq_add_neg]
  · have : Set.range (fun v : V => ρ g v - v) = (D.range : Set V) := by
      ext w
      simp [D]
    rw [this, Submodule.span_eq]
  · rw [Submodule.Quotient.eq]
    exact ⟨v, rfl⟩
