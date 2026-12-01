import OMAStatements.S_mo_507875
import Mathlib

open OMA.S_mo_507875 in
theorem OMA.solution : type_of% @OMA.S_mo_507875.main := by
  intro n a b c d x y hdet hx hy
  have key : ∀ u v : ℂ, c * u + d ≠ 0 → c * v + d ≠ 0 →
      mob a b c d u - mob a b c d v = (u - v) / ((c * u + d) * (c * v + d)) := by
    intro u v hu hv
    simp only [mob]
    rw [div_sub_div _ _ hu hv]
    congr 1
    linear_combination (u - v) * hdet
  set D := (∏ i, (c * x i + d)) * ∏ j, (c * y j + d) with hD
  have hD0 : D ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hx i)
    (Finset.prod_ne_zero_iff.mpr fun i _ => hy i)
  have hsum : ∑ σ : Equiv.Perm (Fin n), ∏ i, (mob a b c d (x i) - mob a b c d (y (σ i))) =
      (∑ σ : Equiv.Perm (Fin n), ∏ i, (x i - y (σ i))) / D := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    simp_rw [key _ _ (hx _) (hy _)]
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib,
      Equiv.prod_comp σ (fun j => c * y j + d)]
  simp only [Harmonic]
  rw [hsum, div_eq_zero_iff, or_iff_left hD0]
