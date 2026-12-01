import OMAStatements.S_mo_326335
import Mathlib

open OMA.S_mo_326335 in
theorem OMA.solution : type_of% @OMA.S_mo_326335.main := by
  intro J z τ hτ
  have hs : ∀ w, Summable (fun n : ℤ => jacobiTheta₂_term n w τ) :=
    fun w => (summable_jacobiTheta₂_term_iff w τ).mpr hτ
  have hsplit : ∀ w, truncated J w τ = truncated 0 w τ + correction J w τ := by
    intro w
    have hf : Summable (fun n : ℕ => jacobiTheta₂_term ((n : ℤ) - J) w τ) :=
      (hs w).comp_injective (i := fun n : ℕ => (n : ℤ) - J) (fun a b h => by simpa using h)
    rw [truncated, ← hf.sum_add_tsum_nat_add J]
    simp only [truncated, correction, Nat.cast_add, add_sub_cancel_right, Nat.cast_zero, sub_zero]
    ring
  refine ⟨hsplit z, ?_⟩
  rw [hsplit z, hsplit (-z)]
  have hneg : ∀ n : ℕ, jacobiTheta₂_term ((n : ℤ) - ((0 : ℕ) : ℤ)) (-z) τ =
      jacobiTheta₂_term (-(n : ℤ)) z τ := by
    intro n
    rw [Nat.cast_zero, sub_zero]
    unfold jacobiTheta₂_term
    congr 1
    push_cast
    ring
  have hpos : ∀ n : ℕ, jacobiTheta₂_term ((n : ℤ) - ((0 : ℕ) : ℤ)) z τ =
      jacobiTheta₂_term (n : ℤ) z τ := by
    intro n
    rw [Nat.cast_zero, sub_zero]
  have h1 : Summable (fun n : ℕ => jacobiTheta₂_term (n : ℤ) z τ) :=
    (hs z).comp_injective (i := fun n : ℕ => (n : ℤ)) Nat.cast_injective
  have h2 : Summable (fun n : ℕ => jacobiTheta₂_term (-(n : ℤ)) z τ) :=
    (hs z).comp_injective (i := fun n : ℕ => -(n : ℤ)) (fun a b h => by simpa using h)
  have key := Summable.tsum_of_nat_of_neg (f := fun n : ℤ => jacobiTheta₂_term n z τ) h1 h2
  have h0 : jacobiTheta₂_term 0 z τ = 1 := by
    unfold jacobiTheta₂_term
    simp
  have e : truncated 0 z τ + truncated 0 (-z) τ = jacobiTheta₂ z τ + 1 := by
    unfold truncated
    rw [tsum_congr hpos, tsum_congr hneg, jacobiTheta₂, key, h0]
    ring
  linear_combination e
