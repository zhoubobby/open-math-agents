import OMAStatements.S_mo_44410
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_44410.main := by
  have part1 : ∀ (F : Type) [Field F] (n : ℕ) (c : Fin (n + 1) → F) (s : Finset F), n < s.card →
      (∀ x ∈ s, ∑ m, c m * x ^ (m : ℕ) = 0) → ∀ m, c m = 0 := by
    intro F _ n c s hs hz m
    classical
    let p : F[X] := ∑ j : Fin (n + 1), C (c j) * X ^ (j : ℕ)
    have heval : ∀ x, p.eval x = ∑ j, c j * x ^ (j : ℕ) := by
      intro x; simp [p, eval_finset_sum]
    have hdeg : p.natDegree ≤ n := by
      apply natDegree_sum_le_of_forall_le
      intro j _
      exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    have hp : p = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p s
      (fun x hx => by rw [heval]; exact hz x hx) (by omega)
    have hcoeff : p.coeff m = c m := by
      simp only [p, finset_sum_coeff, coeff_C_mul, coeff_X_pow]
      rw [Finset.sum_eq_single m]
      · simp
      · intro j _ hj
        rw [if_neg (fun h => hj (Fin.ext h.symm))]; simp
      · simp
    rw [← hcoeff, hp, coeff_zero]
  refine ⟨part1, ?_⟩
  intro F _ hinf n c hz
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq F (n + 1)
  exact part1 F n c s (by omega) (fun x _ => hz x)
