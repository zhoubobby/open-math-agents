import OMAStatements.S_mo_299939
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_299939.main := by
  intro n A
  have hent : ∀ i i', (A * A.transpose) i i' = ∑ j, A i j * A i' j := by
    intro i i'; simp [Matrix.mul_apply]
  constructor
  · intro hA
    have hrow : ∀ i i', ∑ j, A i j * A i' j = if i = i' then 1 else 0 := by
      intro i i'; rw [← hent, hA, Matrix.one_apply]
    have hsq1 : ∀ x : ℤ, x ≠ 0 → 1 ≤ x * x := by
      intro x hx
      rcases lt_or_gt_of_ne hx with h | h <;> nlinarith
    have hex : ∀ i, ∃ j, A i j ≠ 0 := by
      intro i
      by_contra hc
      push Not at hc
      have := hrow i i
      simp [hc] at this
    choose f hf using hex
    have hzero : ∀ i j, j ≠ f i → A i j = 0 := by
      intro i j hj
      by_contra hne
      have hs := hrow i i
      rw [if_pos rfl] at hs
      have hle : A i (f i) * A i (f i) + A i j * A i j ≤ ∑ k, A i k * A i k := by
        rw [← Finset.sum_pair (f := fun k => A i k * A i k) (Ne.symm hj)]
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro k _ _; exact mul_self_nonneg _
      have := hsq1 _ (hf i)
      have := hsq1 _ hne
      linarith
    have hsq : ∀ i, A i (f i) * A i (f i) = 1 := by
      intro i
      have hs := hrow i i
      rw [if_pos rfl, Finset.sum_eq_single (f i)] at hs
      · exact hs
      · intro j _ hj; rw [hzero i j hj, zero_mul]
      · simp
    have hinj : Function.Injective f := by
      intro i i' hii
      by_contra hne
      have hs := hrow i i'
      rw [if_neg hne, Finset.sum_eq_single (f i)] at hs
      · rw [hii] at hs
        rcases mul_eq_zero.mp hs with h | h
        · exact hf i (by rw [hii]; exact h)
        · exact hf i' h
      · intro j _ hj; rw [hzero i j hj, zero_mul]
      · simp
    let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
    refine ⟨σ, fun i => A i (f i), fun i => ?_, fun i j => ?_⟩
    · have := hsq i
      have h2 : (A i (f i) - 1) * (A i (f i) + 1) = 0 := by linear_combination this
      rcases mul_eq_zero.mp h2 with h | h
      · left; linarith
      · right; linarith
    · show A i j = if j = f i then A i (f i) else 0
      split_ifs with h
      · rw [h]
      · exact hzero i j h
  · rintro ⟨σ, ε, hε, hA⟩
    ext i i'
    rw [hent, Finset.sum_eq_single (σ i)]
    · rw [hA i (σ i), hA i' (σ i), if_pos rfl, Matrix.one_apply]
      by_cases h : i = i'
      · subst h
        rw [if_pos rfl, if_pos rfl]
        rcases hε i with e | e <;> rw [e] <;> norm_num
      · rw [if_neg (fun e => h (σ.injective e)), if_neg h, mul_zero]
    · intro j _ hj
      rw [hA i j, if_neg hj, zero_mul]
    · simp
