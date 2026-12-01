import OMAStatements.S_mo_346972
import Mathlib

open OMA.S_mo_346972 in
theorem OMA.solution : type_of% @OMA.S_mo_346972.main := by
  have b2 : ∀ c : ZMod 2,
      (Finset.univ.filter fun A : Matrix (Fin 2) (Fin 2) (ZMod 2) => A.det ≠ c).card ≤ 10 := by
    simp only [Matrix.det_fin_two]
    decide +kernel
  have e2 : (Finset.univ.filter fun A : Matrix (Fin 2) (Fin 2) (ZMod 2) => A.det ≠ 1).card = 10 := by
    simp only [Matrix.det_fin_two]
    decide +kernel
  have b3 : ∀ c : ZMod 3,
      (Finset.univ.filter fun A : Matrix (Fin 2) (Fin 2) (ZMod 3) => A.det ≠ c).card ≤ 57 := by
    simp only [Matrix.det_fin_two]
    decide +kernel
  have e3 : (Finset.univ.filter fun A : Matrix (Fin 2) (Fin 2) (ZMod 3) => A.det ≠ 1).card = 57 := by
    simp only [Matrix.det_fin_two]
    decide +kernel
  have n2 : N 2 2 = 11 := by decide
  have n3 : N 3 2 = 58 := by decide
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · show Covers (ZMod 2) 2 (N 2 2)
    rw [n2]
    intro Q hQ c
    by_contra hc
    push Not at hc
    have hsub : Q ⊆ Finset.univ.filter (fun A : Matrix (Fin 2) (Fin 2) (ZMod 2) => A.det ≠ c) :=
      fun A hA => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc A hA⟩
    have := Finset.card_le_card hsub
    have := b2 c
    omega
  · intro m hm
    by_contra hlt
    push Not at hlt
    rw [n2] at hlt
    obtain ⟨A, hA, hdet⟩ := hm (Finset.univ.filter (fun A : Matrix (Fin 2) (Fin 2) (ZMod 2) => A.det ≠ 1))
      (by rw [e2]; omega) 1
    exact (Finset.mem_filter.mp hA).2 hdet
  · show Covers (ZMod 3) 2 (N 3 2)
    rw [n3]
    intro Q hQ c
    by_contra hc
    push Not at hc
    have hsub : Q ⊆ Finset.univ.filter (fun A : Matrix (Fin 2) (Fin 2) (ZMod 3) => A.det ≠ c) :=
      fun A hA => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc A hA⟩
    have := Finset.card_le_card hsub
    have := b3 c
    omega
  · intro m hm
    by_contra hlt
    push Not at hlt
    rw [n3] at hlt
    obtain ⟨A, hA, hdet⟩ := hm (Finset.univ.filter (fun A : Matrix (Fin 2) (Fin 2) (ZMod 3) => A.det ≠ 1))
      (by rw [e3]; omega) 1
    exact (Finset.mem_filter.mp hA).2 hdet
