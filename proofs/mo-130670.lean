import OMAStatements.S_mo_130670
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_130670.main := by
  intro n β A B p E hE hout hin _
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  set x := (B - A) *ᵥ p with hx
  have hL2 : ‖WithLp.toLp 2 x‖ ≤ ∑ i, |x i| := by
    rw [EuclideanSpace.norm_eq]
    have h1 : ∑ i, ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) i‖ ^ 2 ≤ (∑ i, |x i|) ^ 2 := by
      have := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |x i|)
        (fun i _ => abs_nonneg _)
      simpa [sq_abs] using this
    calc Real.sqrt _ ≤ Real.sqrt ((∑ i, |x i|) ^ 2) := Real.sqrt_le_sqrt h1
      _ = ∑ i, |x i| := Real.sqrt_sq (Finset.sum_nonneg (fun i _ => abs_nonneg _))
  have hL1 : ∑ i, |x i| ≤ ∑ i, ∑ j, |(B - A) i j * p j| := by
    apply Finset.sum_le_sum
    intro i _
    rw [hx, Matrix.mulVec, dotProduct]
    exact Finset.abs_sum_le_sum_abs _ _
  have hsplit : ∑ i, ∑ j, |(B - A) i j * p j| = ∑ e ∈ E, |(B - A) e.1 e.2 * p e.2| := by
    rw [← Finset.sum_product' (s := Finset.univ) (t := Finset.univ)
      (f := fun i j => |(B - A) i j * p j|)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro e _ he
    simp [Matrix.sub_apply, hout e he]
  have hbound : ∑ e ∈ E, |(B - A) e.1 e.2 * p e.2| ≤
      ∑ e ∈ E, ((OMA.S_mo_130670.weight A p e : NNReal) : ℝ) * 2 := by
    apply Finset.sum_le_sum
    intro e he
    have hw : ((OMA.S_mo_130670.weight A p e : NNReal) : ℝ) = |A e.1 e.2 * p e.2| := rfl
    rw [hw, Matrix.sub_apply]
    have hb := hin e he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with h | h | h <;> rw [h]
    · rw [zero_sub, neg_mul, abs_neg]; nlinarith [abs_nonneg (A e.1 e.2 * p e.2)]
    · rw [show (-A e.1 e.2 - A e.1 e.2) * p e.2 = -2 * (A e.1 e.2 * p e.2) by ring, abs_mul]
      norm_num; nlinarith [abs_nonneg (A e.1 e.2 * p e.2)]
    · rw [show (2 * A e.1 e.2 - A e.1 e.2) * p e.2 = A e.1 e.2 * p e.2 by ring]
      nlinarith [abs_nonneg (A e.1 e.2 * p e.2)]
  have hW : ∑ e ∈ E, ((OMA.S_mo_130670.weight A p e : NNReal) : ℝ) ≤
      (OMA.S_mo_130670.largestWeight A p β : ℝ) := by
    rw [← NNReal.coe_sum]
    apply NNReal.coe_le_coe.mpr
    unfold OMA.S_mo_130670.largestWeight
    exact Finset.le_sup (f := fun E => ∑ e ∈ E, OMA.S_mo_130670.weight A p e)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hE⟩)
  rw [← Finset.sum_mul] at hbound
  linarith
