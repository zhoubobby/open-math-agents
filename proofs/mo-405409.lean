import OMAStatements.S_mo_405409
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_405409.main := by
  intro n A _
  refine ⟨fun hodd => ?_, fun h0 => ?_⟩
  · have heven : Even (A.det - A.permanent) := by
      rw [Matrix.det_apply, Matrix.permanent, ← Finset.sum_sub_distrib]
      apply Finset.even_sum
      intro σ _
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
      · rw [hs, one_smul, sub_self]; exact Even.zero
      · rw [hs, Units.neg_smul, one_smul]
        exact ⟨-(∏ i, A (σ i) i), by ring⟩
    have hperm : Odd A.permanent := by
      have : A.permanent = A.det - (A.det - A.permanent) := by ring
      rw [this]
      exact hodd.sub_even heven
    intro hz
    rw [hz] at hperm
    exact (Int.not_odd_iff_even.mpr Even.zero) hperm
  · rw [Matrix.permanent] at h0 ⊢
    have hnn : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
        0 ≤ ∏ i, (Matrix.of fun i j => |A i j|) (σ i) i := by
      intro σ _
      exact Finset.prod_nonneg fun i _ => by simp
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0
    apply Finset.sum_eq_zero
    intro σ hσ
    have := hz σ hσ
    simp only [Matrix.of_apply] at this
    rw [← Finset.abs_prod] at this
    exact abs_eq_zero.mp this
