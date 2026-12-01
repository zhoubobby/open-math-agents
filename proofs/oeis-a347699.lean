import OMAStatements.S_oeis_a347699
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a347699.main := by
  intro k l _
  let S : OMA.S_oeis_a347699.Columns k := (Finset.univ : Finset (Fin k)).val.map OMA.S_oeis_a347699.singletonColumn
  have hSc : Multiset.card S = k := by simp [S]
  have hrel1 : ∀ (σ : Equiv.Perm (Fin k)) (i : Fin k),
      OMA.S_oeis_a347699.relabel σ (OMA.S_oeis_a347699.singletonColumn i) = OMA.S_oeis_a347699.singletonColumn (σ i) := by
    intro σ i
    apply Subtype.ext
    simp [OMA.S_oeis_a347699.relabel, OMA.S_oeis_a347699.singletonColumn]
  have hSmap : ∀ σ : Equiv.Perm (Fin k), S.map (OMA.S_oeis_a347699.relabel σ) = S := by
    intro σ
    simp only [S, Multiset.map_map, Function.comp_def, hrel1]
    conv_rhs => rw [← Multiset.map_univ_val_equiv σ]
    rw [Multiset.map_map]
    rfl
  have hSnd : S.Nodup := by
    apply Multiset.Nodup.map _ (Finset.univ : Finset (Fin k)).nodup
    intro i j h
    have := congrArg Subtype.val h
    simpa [OMA.S_oeis_a347699.singletonColumn] using this
  have hSle : ∀ c : Multiset {s : Finset (Fin k) // s.Nonempty}, (∀ i, OMA.S_oeis_a347699.singletonColumn i ∈ c) → S ≤ c := by
    intro c hc
    rw [Multiset.le_iff_subset hSnd]
    intro x hx
    simp only [S, Multiset.mem_map] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact hc i
  let e : OMA.S_oeis_a347699.nonzeroMatrices k l ≃ OMA.S_oeis_a347699.minimalCovers k l :=
    { toFun := fun m => ⟨m.1 + S, by
        refine ⟨?_, ?_⟩
        · rw [Multiset.card_add, m.2, hSc]; ring
        · intro i
          apply Multiset.mem_add.mpr; right
          simp only [S, Multiset.mem_map]
          exact ⟨i, Finset.mem_univ i, rfl⟩⟩
      invFun := fun c => ⟨c.1 - S, by
        rw [Multiset.card_sub (hSle c.1 c.2.2), c.2.1, hSc]; omega⟩
      left_inv := fun m => by
        apply Subtype.ext
        simp
      right_inv := fun c => by
        apply Subtype.ext
        simp [Multiset.sub_add_cancel (hSle c.1 c.2.2)] }
  refine ⟨Quot.congr e ?_⟩
  intro a b
  unfold OMA.S_oeis_a347699.matrixRel OMA.S_oeis_a347699.coverRel
  apply exists_congr
  intro σ
  show _ ↔ (a.1 + S).map (OMA.S_oeis_a347699.relabel σ) = b.1 + S
  rw [Multiset.map_add, hSmap]
  exact ⟨fun h => by rw [h], fun h => add_right_cancel h⟩
