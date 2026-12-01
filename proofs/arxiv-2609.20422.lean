import OMAStatements.S_arxiv_2609_20422
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_20422.main := by
  intro k hk M hM h1 hk1
  classical
  let P : ℕ → Prop := fun i => ∀ t, i ≤ t → t ≤ k → t ∈ M
  let g : ℕ → ℕ := fun i => if P i then i - 1 else i
  have hMk : ∀ i ∈ M, 1 ≤ i ∧ i ≤ k := fun i hi => Finset.mem_Icc.mp (hM hi)
  have hP1 : ¬ P 1 := by
    intro hp
    have hsub : Finset.Icc 1 k ⊆ M := fun t ht => hp t (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc] at this
    omega
  apply Finset.card_le_card_of_injOn g
  · intro i hi
    have hi' := hMk i hi
    have goal : ∀ x, (x = i - 1 ∨ x = i) → 1 ≤ x → x ≤ k - 1 →
        x ∈ (M.biUnion fun i => ({i - 1, i} : Finset ℕ)) ∩ Finset.Icc 1 (k - 1) := by
      intro x hx hx1 hx2
      refine Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩, Finset.mem_Icc.mpr ⟨hx1, hx2⟩⟩
      rcases hx with h | h <;> simp [h]
    by_cases hp : P i
    · have hi2 : 2 ≤ i := by
        by_contra hlt
        have : i = 1 := by omega
        exact hP1 (this ▸ hp)
      show (if P i then i - 1 else i) ∈ _
      rw [if_pos hp]
      exact goal _ (Or.inl rfl) (by omega) (by omega)
    · have hik : i ≠ k := by
        intro he
        apply hp
        intro t ht1 ht2
        have : t = i := by omega
        rw [this]; exact hi
      show (if P i then i - 1 else i) ∈ _
      rw [if_neg hp]
      exact goal _ (Or.inr rfl) (by omega) (by omega)
  · intro a ha b hb hab
    simp only [g] at hab
    have ha' := hMk a ha
    have hb' := hMk b hb
    by_cases hpa : P a <;> by_cases hpb : P b <;> simp only [hpa, hpb, if_true, if_false] at hab
    · have h2a : 2 ≤ a := by
        by_contra hlt; exact hP1 ((show a = 1 by omega) ▸ hpa)
      have h2b : 2 ≤ b := by
        by_contra hlt; exact hP1 ((show b = 1 by omega) ▸ hpb)
      omega
    · exfalso
      apply hpb
      intro t ht1 ht2
      by_cases hta : a ≤ t
      · exact hpa t hta ht2
      · have : t = b := by omega
        rw [this]; exact hb
    · exfalso
      apply hpa
      intro t ht1 ht2
      by_cases htb : b ≤ t
      · exact hpb t htb ht2
      · have : t = a := by omega
        rw [this]; exact ha
    · exact hab
