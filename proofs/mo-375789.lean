import OMAStatements.S_mo_375789
import Mathlib

open Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_375789.main := by
  intro h
  let s : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  have hss : s * s = 1 := Equiv.swap_mul_self 0 1
  let B : Subgroup (Equiv.Perm (Fin 4)) :=
    { carrier := {1, s}
      mul_mem' := by
        rintro a b (rfl | rfl) (rfl | rfl) <;> simp [hss]
      one_mem' := Or.inl rfl
      inv_mem' := by
        rintro a (rfl | rfl)
        · simp
        · right; simp [s, Equiv.swap_inv] }
  let x : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  let y : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 2 3
  let F : Finset (Equiv.Perm (Fin 4)) := {1, s}
  have hBF : (B : Set (Equiv.Perm (Fin 4))) = (F : Set (Equiv.Perm (Fin 4))) := by
    show ({1, s} : Set (Equiv.Perm (Fin 4))) = (({1, s} : Finset (Equiv.Perm (Fin 4))) : Set _)
    simp
  have hx : ({x} : Set (Equiv.Perm (Fin 4))) = (({x} : Finset _) : Set _) := by simp
  have hy : ({y} : Set (Equiv.Perm (Fin 4))) = (({y} : Finset _) : Set _) := by simp
  have hcard : ∀ T : Finset (Equiv.Perm (Fin 4)), Nat.card ↥(T : Set (Equiv.Perm (Fin 4))) = T.card := by
    intro T; rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hcardB : Nat.card B = F.card := by
    rw [← hcard F, ← hBF]; rfl
  have hdisj : Disjoint ((B : Set (Equiv.Perm (Fin 4))) * ({x} : Set _) * (B : Set _))
      ((B : Set (Equiv.Perm (Fin 4))) * ({y} : Set _) * (B : Set _)) := by
    rw [hBF, hx, hy, ← Finset.coe_mul, ← Finset.coe_mul, ← Finset.coe_mul, ← Finset.coe_mul,
      Finset.disjoint_coe]
    decide +kernel
  have key := h (Equiv.Perm (Fin 4)) B x y hdisj
  rw [hcardB, hBF, hx, hy] at key
  simp only [← Finset.coe_mul, hcard] at key
  revert key
  decide +kernel
