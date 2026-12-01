import OMAStatements.S_mo_334247
import Mathlib

open MvPolynomial OMA.S_mo_334247 in
theorem OMA.solution : type_of% @OMA.S_mo_334247.main := by
  intro k _ _
  have hX0 : (X 0 : MvPolynomial (Fin 2) k) = monomial (Finsupp.single 0 1) 1 := rfl
  have hX1 : (X 1 : MvPolynomial (Fin 2) k) = monomial (Finsupp.single 1 1) 1 := rfl
  have h1 : (1 : MvPolynomial (Fin 2) k) = monomial 0 1 := rfl
  have mem : ∀ (s t : Fin 2 →₀ ℕ) (c : k), s ∈ (monomial t c).support → s = t :=
    fun s t c hs => Finset.mem_singleton.mp (support_monomial_subset hs)
  refine ⟨⟨X 0, X 1 - X 0, X 0, -X 0, 1, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨X 0 + 1, X 1, X 0, X 1, 1, -1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · refine ⟨1, one_ne_zero, ?_⟩
    simp [pderiv_X]
  · intro h
    have h2 := congrArg Prod.snd h
    simp only at h2
    have : (X 0 : MvPolynomial (Fin 2) k) = 0 := by linear_combination -h2
    exact X_ne_zero 0 this
  · refine ⟨X_ne_zero 0, ?_, ?_⟩
    · intro s hs
      rw [hX0] at hs
      rw [mem _ _ _ hs]; simp [wdeg]
    · intro s hs
      simp at hs
  · refine ⟨neg_ne_zero.mpr (X_ne_zero 0), ?_, ?_⟩
    · intro s hs
      rw [support_neg, hX0] at hs
      rw [mem _ _ _ hs]; simp [wdeg]
    · intro s hs
      rw [show X 1 - X 0 - -X 0 = (X 1 : MvPolynomial (Fin 2) k) by ring, hX1] at hs
      rw [mem _ _ _ hs]; simp [wdeg]
  · exact ⟨Finsupp.single 0 1, 1, one_ne_zero, hX0⟩
  · exact ⟨Finsupp.single 0 1, -1, by norm_num, by rw [hX0, ← map_neg]⟩
  · ring
  · refine ⟨1, one_ne_zero, ?_⟩
    simp [pderiv_X]
  · intro h
    have h2 := congrArg Prod.fst h
    simp only at h2
    have : (1 : MvPolynomial (Fin 2) k) = 0 := by linear_combination h2
    exact one_ne_zero this
  · refine ⟨X_ne_zero 0, ?_, ?_⟩
    · intro s hs
      rw [hX0] at hs
      rw [mem _ _ _ hs]; simp [wdeg]
    · intro s hs
      rw [show X 0 + 1 - X 0 = (1 : MvPolynomial (Fin 2) k) by ring, h1] at hs
      rw [mem _ _ _ hs]; simp [wdeg]
  · refine ⟨X_ne_zero 1, ?_, ?_⟩
    · intro s hs
      rw [hX1] at hs
      rw [mem _ _ _ hs]; simp [wdeg]
    · intro s hs
      simp at hs
  · exact ⟨Finsupp.single 0 1, 1, one_ne_zero, hX0⟩
  · exact ⟨Finsupp.single 1 1, 1, one_ne_zero, hX1⟩
  · norm_num
