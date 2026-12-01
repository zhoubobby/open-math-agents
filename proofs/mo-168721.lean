import OMAStatements.S_mo_168721
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_168721.main := by
  intro k n hkn A
  let ι : Fin (k + 1) → Fin n := fun i => ⟨i, by omega⟩
  have hι : Function.Injective ι := by
    intro a b hab; apply Fin.ext; have := congrArg Fin.val hab; simpa [ι] using this
  let f : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin k → ℝ) := Matrix.mulVecLin (A.submatrix id ι)
  have hker : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let v : Fin n → ℝ := fun j => if h : j.val < k + 1 then w ⟨j, h⟩ else 0
  have hvι : ∀ i, v (ι i) = w i := by
    intro i
    show (if h : (i : ℕ) < k + 1 then w ⟨i, h⟩ else 0) = w i
    rw [dif_pos i.2]
  refine ⟨v, ?_, ?_, ?_⟩
  · intro hv
    apply hw0
    funext i
    rw [← hvι i, hv]; rfl
  · funext r
    have hsum : ∀ g : Fin n → ℝ, (∀ j : Fin n, ¬ j.val < k + 1 → g j = 0) →
        ∑ j, g j = ∑ i, g (ι i) := by
      intro g hg
      rw [← Finset.sum_image (fun a _ b _ h => hι h)]
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      apply hg
      intro hlt
      exact hj (Finset.mem_image.mpr ⟨⟨j, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    rw [LinearMap.mem_ker] at hw
    have hfw : ∑ i, A r (ι i) * w i = 0 := congrFun hw r
    change ∑ j, A r j * v j = 0
    rw [hsum _ (fun j hj => by
      show A r j * (if h : (j : ℕ) < k + 1 then w ⟨j, h⟩ else 0) = 0
      rw [dif_neg hj, mul_zero])]
    simp only [hvι]
    exact hfw
  · intro j hj
    have : ¬ j.val < k + 1 := by omega
    show (if h : (j : ℕ) < k + 1 then w ⟨j, h⟩ else 0) = 0
    rw [dif_neg this]
