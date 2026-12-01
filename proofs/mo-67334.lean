import OMAStatements.S_mo_67334
import Mathlib

open OMA.S_mo_67334 in
theorem OMA.solution : type_of% @OMA.S_mo_67334.main := by
  refine ⟨by decide, by unfold CoversPairs V; decide, ?_, by unfold CoversPairs V; decide⟩
  intro F hF hcov
  have hdeg : ∀ x ∈ V, 2 ≤ (F.filter (fun b => x ∈ b)).card := by
    intro x hx
    by_contra hlt
    push Not at hlt
    have hle : (F.filter (fun b => x ∈ b)).card ≤ 1 := by omega
    -- pick a partner y of x
    obtain ⟨y, hy, hxy⟩ : ∃ y ∈ V, x ≠ y := by
      by_cases h1 : x = 1
      · exact ⟨2, by decide, by omega⟩
      · exact ⟨1, by decide, h1⟩
    obtain ⟨b, hb, hxb, _⟩ := hcov x hx y hy hxy
    have hbmem : b ∈ F.filter (fun b => x ∈ b) := Finset.mem_filter.mpr ⟨hb, hxb⟩
    have hVb : V ⊆ b := by
      intro z hz
      by_cases hzx : z = x
      · rw [hzx]; exact hxb
      · obtain ⟨b', hb', hxb', hzb'⟩ := hcov x hx z hz (Ne.symm hzx)
        have hb'mem : b' ∈ F.filter (fun b => x ∈ b) := Finset.mem_filter.mpr ⟨hb', hxb'⟩
        have : b' = b := Finset.card_le_one.mp hle b' hb'mem b hbmem
        rw [← this]; exact hzb'
    have := Finset.card_le_card hVb
    rw [(hF b hb).1] at this
    simp [V] at this
  have hsum : ∑ b ∈ F, b.card = ∑ x ∈ V, (F.filter (fun b => x ∈ b)).card := by
    have e1 : ∀ b ∈ F, b.card = ∑ x ∈ V, (if x ∈ b then 1 else 0) := by
      intro b hb
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext x; simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨(hF b hb).2 h, h⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_boole, Nat.cast_id]
  have h5 : ∑ b ∈ F, b.card = 5 * F.card := by
    rw [Finset.sum_congr rfl (fun b hb => (hF b hb).1), Finset.sum_const, smul_eq_mul, mul_comm]
  have h16 : 16 ≤ ∑ x ∈ V, (F.filter (fun b => x ∈ b)).card := by
    calc 16 = ∑ _x ∈ V, 2 := by simp [V]
      _ ≤ _ := Finset.sum_le_sum hdeg
  omega
