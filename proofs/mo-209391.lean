import OMAStatements.S_mo_209391
import Mathlib

open Topology OMA.S_mo_209391 in
theorem OMA.solution : type_of% @OMA.S_mo_209391.main := by
  refine ⟨fun X _ _ ⟨f, hf, hd, hns⟩ hT2 => ?_, ?_⟩
  · have hc : IsCompact (Set.range f) := isCompact_range hf.continuous
    have hcl : IsClosed (Set.range f) := hc.isClosed
    have h : Set.range f = Set.univ := by
      rw [← hcl.closure_eq]
      exact hd.closure_eq
    exact hns (Set.range_eq_univ.mp h)
  · let e : ℕ ≃ CofiniteTopology ℕ := CofiniteTopology.of
    let f : CofiniteTopology ℕ → CofiniteTopology ℕ := fun x => e (e.symm x + 1)
    have hinj : Function.Injective f := by
      intro a b h
      have := e.injective h
      have := Nat.succ_injective this
      exact e.symm.injective this
    have hrange : ∀ y, y ≠ e 0 → y ∈ Set.range f := by
      intro y hy
      refine ⟨e (e.symm y - 1), ?_⟩
      have h1 : e.symm y ≠ 0 := by
        intro h0
        apply hy
        rw [← h0, Equiv.apply_symm_apply]
      simp only [f, Equiv.symm_apply_apply]
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h1), Equiv.apply_symm_apply]
    have hnot : e 0 ∉ Set.range f := by
      rintro ⟨x, hx⟩
      have := e.injective hx
      omega
    have hcont : Continuous f := by
      rw [continuous_def]
      intro s hs
      rw [CofiniteTopology.isOpen_iff] at hs ⊢
      intro hne
      obtain ⟨x, hx⟩ := hne
      have hsc := hs ⟨f x, hx⟩
      rw [← Set.preimage_compl]
      exact hsc.preimage hinj.injOn
    have hopen : IsOpenMap f := by
      intro U hU
      rw [CofiniteTopology.isOpen_iff] at hU ⊢
      rintro ⟨y, x, hx, rfl⟩
      have hUc := hU ⟨x, hx⟩
      refine ((hUc.image f).union (Set.finite_singleton (e 0))).subset ?_
      intro y hy
      by_cases h0 : y = e 0
      · exact Or.inr h0
      · obtain ⟨z, rfl⟩ := hrange y h0
        left
        refine ⟨z, ?_, rfl⟩
        intro hz
        exact hy ⟨z, hz, rfl⟩
    refine ⟨f, (IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj hopen).isEmbedding,
      ?_, fun hs => hnot (hs (e 0))⟩
    rw [DenseRange, dense_iff_inter_open]
    intro U hU hne
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hUc := (CofiniteTopology.isOpen_iff.mp hU) hne
    have hUsub : U ⊆ {e 0} := by
      intro y hy
      by_contra h0
      have : y ∈ U ∩ Set.range f := ⟨hy, hrange y h0⟩
      rw [hemp] at this
      exact this
    have hfin : (Set.univ : Set (CofiniteTopology ℕ)).Finite := by
      rw [← Set.union_compl_self U]
      exact ((Set.finite_singleton _).subset hUsub).union hUc
    have : Finite (CofiniteTopology ℕ) := Set.finite_univ_iff.mp hfin
    have : Finite ℕ := Finite.of_equiv _ e.symm
    exact not_finite ℕ
