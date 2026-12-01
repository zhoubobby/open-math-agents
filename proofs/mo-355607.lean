import OMAStatements.S_mo_355607
import Mathlib

open OMA.S_mo_355607

theorem OMA.solution : type_of% @OMA.S_mo_355607.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y f r s hr hs
    constructor
    · rintro rfl
      exact hs
    · rintro ⟨⟨y1, hy1⟩, hall⟩
      obtain ⟨⟨y0, hy0⟩, hsall⟩ := hs
      obtain ⟨x0, hx0⟩ := hall y0
      obtain ⟨x1, hx1⟩ := hsall y1
      have h1 : r ≤ s := le_trans hx0 (hy0 x0)
      have h2 : s ≤ r := le_trans hx1 (hy1 x1)
      exact le_antisymm h1 h2
  · intro X Y f e r hsym ⟨⟨x0, hx0⟩, hall⟩
    refine ⟨⟨e x0, fun x => ?_⟩, fun y => ?_⟩
    · show f x (e x0) ≤ r
      rw [hsym, Equiv.symm_apply_apply]
      exact hx0 _
    · obtain ⟨y', hy'⟩ := hall (e.symm y)
      refine ⟨e.symm y', ?_⟩
      show r ≤ f (e.symm y') y
      rw [hsym, Equiv.apply_symm_apply]
      exact hy'
  · refine ⟨fun p => Real.cos p.2 + 2 * Real.sin p.1, ?_, ?_, ?_⟩
    · fun_prop
    · refine ⟨⟨-(Real.pi / 2), fun y => ?_⟩, fun x => ⟨0, ?_⟩⟩
      · simp only [Real.sin_neg, Real.sin_pi_div_two]
        linarith [Real.cos_le_one y]
      · simp only [Real.cos_zero]
        linarith [Real.neg_one_le_sin x]
    · refine ⟨⟨Real.pi, fun x => ?_⟩, fun y => ⟨Real.pi / 2, ?_⟩⟩
      · simp only [Real.cos_pi]
        linarith [Real.sin_le_one x]
      · simp only [Real.sin_pi_div_two]
        linarith [Real.neg_one_le_cos y]
