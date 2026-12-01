import OMAStatements.S_arxiv_2308_02186
import Mathlib

open OMA.S_arxiv_2308_02186 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2308_02186.main := by
  intro M w hw _ p l hp hpl hlM
  set B := ∑ i ∈ Finset.Ioc p l, w i with hB
  have hsplit : partialSum w l = partialSum w p + B := by
    simp only [partialSum, hB]
    rw [show Finset.Icc 1 l = Finset.Ioc 0 l from rfl, show Finset.Icc 1 p = Finset.Ioc 0 p from rfl,
      ← Finset.sum_Ioc_consecutive _ (Nat.zero_le p) hpl.le]
  have hBpos : 0 < B := by
    apply Finset.sum_pos
    · intro i hi
      rw [Finset.mem_Ioc] at hi
      exact hw i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    · exact ⟨l, Finset.mem_Ioc.mpr ⟨hpl, le_rfl⟩⟩
  have hfl : ⌊partialSum w p⌋ ≤ ⌊partialSum w l⌋ := Int.floor_mono (by rw [hsplit]; linarith)
  have h1 : μ w p < μ w l ↔ 1 - u w p ≤ B := by
    simp only [μ, u, Int.fract]
    rw [add_lt_add_iff_right, Int.lt_iff_add_one_le, Int.le_floor, hsplit]
    push_cast
    constructor <;> intro h <;> linarith
  have h2 : μ w p = μ w l ↔ B < 1 - u w p := by
    rw [← not_le, ← h1]
    simp only [μ]
    constructor
    · intro h; rw [h]; exact lt_irrefl _
    · intro h; push Not at h; omega
  refine ⟨h1, h2, ?_⟩
  simp only [μ, u, Int.fract]
  rw [add_left_inj]
  constructor
  · intro h
    rw [← h]
    linarith [hsplit]
  · intro h
    have : ((⌊partialSum w l⌋ : ℤ) : ℝ) = ((⌊partialSum w p⌋ : ℤ) : ℝ) := by
      linarith [hsplit]
    exact_mod_cast this.symm
