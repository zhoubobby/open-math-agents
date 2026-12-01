import OMAStatements.S_mo_129276
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_129276.main := by
  intro n
  set h : ℝ := 2 ^ n with hh
  have hpos : 0 < h := zpow_pos two_pos n
  set M := ⌊Real.pi * h⌋ with hMdef
  have hM0 : 0 ≤ M := Int.floor_nonneg.mpr (by positivity)
  have hS1 : {i : ℤ | (Set.Ico ((i : ℝ) / h) (((i : ℝ) + 1) / h) ∩
      Set.Icc 0 Real.pi).Nonempty} = Set.Icc 0 M := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, hx3, hx4⟩
      have h1 : (i : ℝ) ≤ Real.pi * h := by
        rw [div_le_iff₀ hpos] at hx1; nlinarith
      have h2 : (0 : ℝ) < (i : ℝ) + 1 := by
        rw [lt_div_iff₀ hpos] at hx2; nlinarith
      refine ⟨?_, Int.le_floor.mpr h1⟩
      have : (-1 : ℝ) < i := by linarith
      have : (-1 : ℤ) < i := by exact_mod_cast this
      omega
    · rintro ⟨hi0, hiM⟩
      refine ⟨(i : ℝ) / h, ⟨le_rfl, ?_⟩, ?_, ?_⟩
      · exact div_lt_div_of_pos_right (by linarith) hpos
      · exact div_nonneg (by exact_mod_cast hi0) hpos.le
      · rw [div_le_iff₀ hpos]
        have := Int.le_floor.mp hiM
        linarith
  have hS2 : {i : ℤ | Set.Ico ((i : ℝ) / h) (((i : ℝ) + 1) / h) ⊆
      Set.Icc 0 Real.pi} = Set.Icc 0 (M - 1) := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    have hsubiff : ∀ a b : ℝ, a < b → (Set.Ico a b ⊆ Set.Icc 0 Real.pi ↔ 0 ≤ a ∧ b ≤ Real.pi) := by
      intro a b hab
      constructor
      · intro hs
        refine ⟨(hs ⟨le_rfl, hab⟩).1, ?_⟩
        by_contra hb
        push Not at hb
        have hmem : max a ((Real.pi + b) / 2) ∈ Set.Ico a b :=
          ⟨le_max_left _ _, max_lt hab (by linarith)⟩
        have := (hs hmem).2
        have := le_max_right a ((Real.pi + b) / 2)
        linarith
      · rintro ⟨h0, hb⟩ x ⟨hx1, hx2⟩
        exact ⟨h0.trans hx1, hx2.le.trans hb⟩
    rw [hsubiff _ _ (div_lt_div_of_pos_right (by linarith) hpos),
      le_div_iff₀ hpos, div_le_iff₀ hpos, zero_mul]
    constructor
    · rintro ⟨h1, h2⟩
      have hi0 : (0 : ℤ) ≤ i := by exact_mod_cast h1
      have : ((i + 1 : ℤ) : ℝ) ≤ Real.pi * h := by push_cast; linarith
      have := Int.le_floor.mpr this
      omega
    · rintro ⟨hi0, hiM⟩
      refine ⟨by exact_mod_cast hi0, ?_⟩
      have : i + 1 ≤ M := by omega
      have := Int.le_floor.mp this
      push_cast at this
      linarith
  rw [hS1, hS2, ← Finset.coe_Icc, ← Finset.coe_Icc, Set.ncard_coe_finset, Set.ncard_coe_finset,
    Int.card_Icc, Int.card_Icc]
  omega
