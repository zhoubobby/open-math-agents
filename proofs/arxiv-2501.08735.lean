import OMAStatements.S_arxiv_2501_08735
import Mathlib

open OMA.S_arxiv_2501_08735 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2501_08735.main := by
  intro V _ _ G _ d c hd ⟨_, _, hdeg⟩
  -- vertices of S adjacent to v with the other colour number at most d
  have bnot : ∀ a b : Bool, a ≠ b → b = !a := by decide
  have hbound : ∀ (S : Finset V) (v : V), (∀ x ∈ S, c x ≠ c v → G.Adj v x) →
      (S.filter (fun x => c x ≠ c v)).card ≤ d := by
    intro S v hS
    refine le_trans (Finset.card_le_card ?_) (hdeg v)
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, hS x hx.1 hx.2, hx.2⟩
  have hsplit : ∀ (S : Finset V) (b : Bool),
      S.card = (S.filter (fun x => c x ≠ b)).card + (S.filter (fun x => c x ≠ !b)).card := by
    intro S b
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hx
        rcases (show ∀ a b : Bool, a ≠ b ∨ a ≠ !b by decide) (c x) b with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · rw [Finset.disjoint_filter]
      intro x _ h1 h2
      exact (show ∀ a b : Bool, a ≠ b → a ≠ !b → False by decide) (c x) b h1 h2
  constructor
  · intro r K hr hK v hv w hw
    by_contra hvw
    have h1 := hbound K v (fun x hx hne => hK.isClique hv hx (by rintro rfl; exact hne rfl))
    have h2 := hbound K w (fun x hx hne => hK.isClique hw hx (by rintro rfl; exact hne rfl))
    have hcw : c w = !c v := bnot _ _ hvw
    rw [hcw] at h2
    have := hsplit K (c v)
    rw [hK.card_eq] at this
    omega
  · intro r s A B hAB hA hB hadj hmin hmax
    have hAB' : ∀ b ∈ B, ∀ a ∈ A, G.Adj b a := fun b hb a ha => (hadj a ha b hb).symm
    -- a side containing both colours forces the other side to have at most 2d vertices
    have mono : ∀ (X Y : Finset V), (∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) →
        (∀ x ∈ X, ∀ x' ∈ X, c x ≠ c x' → Y.card ≤ 2 * d) := by
      intro X Y hXY x hx x' hx' hne
      have h1 := hbound Y x (fun y hy _ => hXY x hx y hy)
      have h2 := hbound Y x' (fun y hy _ => hXY x' hx' y hy)
      have hcx : c x' = !c x := bnot _ _ hne
      rw [hcx] at h2
      have := hsplit Y (c x)
      omega
    have side : ∀ (X Y : Finset V), (∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) →
        2 * d + 1 ≤ Y.card → 2 * d ≤ X.card → ∀ v ∈ X ∪ Y, ∀ w ∈ X ∪ Y, c v = c w := by
      intro X Y hXY hY hX
      have hXm : ∀ x ∈ X, ∀ x' ∈ X, c x = c x' := by
        intro x hx x' hx'
        by_contra hne
        have := mono X Y hXY x hx x' hx' hne
        omega
      obtain ⟨x0, hx0⟩ : X.Nonempty := by
        rw [← Finset.card_pos]; omega
      have hYm : ∀ y ∈ Y, c y = c x0 := by
        intro y hy
        by_contra hne
        have h1 := hbound X y (fun x hx _ => (hXY x hx y hy).symm)
        have hfx : X.filter (fun x => c x ≠ c y) = X := by
          apply Finset.filter_true_of_mem
          intro x hx
          rw [hXm x hx x0 hx0]
          exact fun h => hne h.symm
        rw [hfx] at h1
        omega
      have hall : ∀ v ∈ X ∪ Y, c v = c x0 := by
        intro v hv
        rcases Finset.mem_union.mp hv with hv | hv
        · exact hXm v hv x0 hx0
        · exact hYm v hv
      intro v hv w hw
      rw [hall v hv, hall w hw]
    rcases le_total r s with h | h
    · rw [max_eq_right h] at hmax
      rw [min_eq_left h] at hmin
      exact side A B hadj (by omega) (by omega)
    · rw [max_eq_left h] at hmax
      rw [min_eq_right h] at hmin
      intro v hv w hw
      rw [Finset.union_comm] at hv hw
      exact side B A hAB' (by omega) (by omega) v hv w hw
