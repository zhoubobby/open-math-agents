import OMAStatements.S_mo_467955
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_467955.main := by
  refine ⟨70, ?_⟩
  intro X _ _ 𝓕 h𝓕
  -- one greedy step
  have stepA : ∀ Y : Finset X, ∃ F ∈ 𝓕, (Y \ F).card * 100 ≤ 99 * Y.card := by
    intro Y
    obtain ⟨F, hF, hY⟩ := h𝓕 Y
    refine ⟨F, hF, ?_⟩
    have h1 : (Y \ F).card + (F ∩ Y).card = Y.card := by
      rw [Finset.inter_comm, ← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter Y F)]
      congr 1; ext x; simp; tauto
    omega
  -- k greedy steps
  have stepB : ∀ (k : ℕ) (Y : Finset X), ∃ T ⊆ 𝓕, T.card ≤ k ∧
      (Y \ T.biUnion id).card * 100 ^ k ≤ 99 ^ k * Y.card := by
    intro k
    induction k with
    | zero => intro Y; exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    | succ k ih =>
      intro Y
      obtain ⟨T, hT, hTc, hY⟩ := ih Y
      obtain ⟨F, hF, hF'⟩ := stepA (Y \ T.biUnion id)
      classical
      refine ⟨insert F T, Finset.insert_subset hF hT, ?_, ?_⟩
      · exact (Finset.card_insert_le _ _).trans (by omega)
      · have e : Y \ (insert F T).biUnion id = (Y \ T.biUnion id) \ F := by
          ext x; simp [Finset.mem_biUnion]; tauto
        rw [e, pow_succ, pow_succ]
        calc ((Y \ T.biUnion id) \ F).card * (100 ^ k * 100)
            = ((Y \ T.biUnion id) \ F).card * 100 * 100 ^ k := by ring
          _ ≤ 99 * (Y \ T.biUnion id).card * 100 ^ k := Nat.mul_le_mul_right _ hF'
          _ = 99 * ((Y \ T.biUnion id).card * 100 ^ k) := by ring
          _ ≤ 99 * (99 ^ k * Y.card) := Nat.mul_le_mul_left _ hY
          _ = 99 ^ k * 99 * Y.card := by ring
  have hpow : 2 * 99 ^ 70 ≤ 100 ^ 70 := by norm_num
  -- strong induction on the size of the set to cover
  have main : ∀ m, ∀ Y : Finset X, Y.card = m → ∃ T ⊆ 𝓕, (∀ x ∈ Y, ∃ F ∈ T, x ∈ F) ∧
      T.card ≤ 70 * (Nat.log 2 m + 1) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro Y hY
      obtain ⟨T1, hT1, hT1c, hrest⟩ := stepB 70 Y
      set Y' := Y \ T1.biUnion id with hY'
      have h2 : 2 * Y'.card ≤ m := by
        rw [← hY]
        have : Y'.card * 100 ^ 70 * 2 ≤ 99 ^ 70 * Y.card * 2 := Nat.mul_le_mul_right _ hrest
        nlinarith
      classical
      by_cases hY0 : Y'.card = 0
      · refine ⟨T1, hT1, ?_, ?_⟩
        · intro x hx
          by_contra hno
          push Not at hno
          have : x ∈ Y' := by
            rw [hY', Finset.mem_sdiff, Finset.mem_biUnion]
            exact ⟨hx, fun ⟨F, hF, hxF⟩ => hno F hF hxF⟩
          rw [Finset.card_eq_zero] at hY0
          rw [hY0] at this
          exact absurd this (Finset.notMem_empty x)
        · have := Nat.zero_le (Nat.log 2 m)
          nlinarith
      · have hlt : Y'.card < m := by omega
        obtain ⟨T2, hT2, hcov2, hT2c⟩ := ih Y'.card hlt Y' rfl
        refine ⟨T1 ∪ T2, Finset.union_subset hT1 hT2, ?_, ?_⟩
        · intro x hx
          by_cases hx' : x ∈ Y'
          · obtain ⟨F, hF, hxF⟩ := hcov2 x hx'
            exact ⟨F, Finset.mem_union_right _ hF, hxF⟩
          · rw [hY', Finset.mem_sdiff] at hx'
            push Not at hx'
            obtain ⟨F, hF, hxF⟩ := Finset.mem_biUnion.mp (hx' hx)
            exact ⟨F, Finset.mem_union_left _ hF, hxF⟩
        · have hlog : Nat.log 2 Y'.card + 1 ≤ Nat.log 2 m := by
            have h1 : Nat.log 2 (2 * Y'.card) ≤ Nat.log 2 m := Nat.log_mono_right h2
            rw [mul_comm, Nat.log_mul_base (by norm_num) hY0] at h1
            exact h1
          calc (T1 ∪ T2).card ≤ T1.card + T2.card := Finset.card_union_le _ _
            _ ≤ 70 + 70 * (Nat.log 2 Y'.card + 1) := by omega
            _ ≤ 70 * (Nat.log 2 m + 1) := by nlinarith
  obtain ⟨T, hT, hcov, hc⟩ := main _ Finset.univ rfl
  exact ⟨T, hT, fun x => hcov x (Finset.mem_univ x), by simpa using hc⟩
