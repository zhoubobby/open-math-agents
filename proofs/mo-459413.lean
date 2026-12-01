import OMAStatements.S_mo_459413
import Mathlib

open OMA.S_mo_459413

theorem OMA.solution : type_of% @OMA.S_mo_459413.main := by
  refine ⟨fun V G => ⟨?_, ?_⟩, ?_⟩
  · -- part 1
    have ext : ∀ t : Set V, G.IsClique t → ∃ m, t ⊆ m ∧ Maximal G.IsClique m := by
      intro t ht
      obtain ⟨m, htm, hm⟩ := zorn_subset_nonempty {s | G.IsClique s}
        (fun c hc hch _ => ⟨⋃₀ c, by
          intro x hx y hy hxy
          obtain ⟨a, ha, hxa⟩ := hx
          obtain ⟨b, hb, hyb⟩ := hy
          rcases hch.total ha hb with h | h
          · exact hc hb (h hxa) hyb hxy
          · exact hc ha hxa (h hyb) hxy,
          fun s hs => Set.subset_sUnion_of_mem hs⟩) t ht
      exact ⟨m, htm, hm⟩
    have hcompl : Gᶜ.IsIndepSet = G.IsClique :=
      funext fun s => propext (SimpleGraph.isIndepSet_compl G)
    unfold WellCovered UniformMaximalCliques
    rw [hcompl]
    constructor
    · intro hU s hs t ht
      obtain ⟨m, htm, hm⟩ := ext t ht
      calc Cardinal.mk t ≤ Cardinal.mk m := Cardinal.mk_le_mk_of_subset htm
        _ = Cardinal.mk s := hU m s hm hs
    · intro hW s t hs ht
      exact le_antisymm (hW t ht s hs.1) (hW s hs t ht.1)
  · -- part 2
    intro hG
    classical
    have card2 : ∀ a b : V, a ≠ b → Cardinal.mk ({a, b} : Set V) = 2 := by
      intro a b hab
      rw [Cardinal.mk_insert (by simpa using hab), Cardinal.mk_singleton]
      exact one_add_one_eq_two
    have tri : ∀ a b u : V, G.Adj a b → G.Adj a u → G.Adj b u → False := by
      intro a b u h1 h2 h3
      apply hG {a, b, u}
      rw [SimpleGraph.is3Clique_triple_iff]
      exact ⟨h1, h2, h3⟩
    have cls : ∀ s, Maximal G.IsClique s → (s = ∅ ∧ IsEmpty V) ∨
        (∃ v, s = {v} ∧ G.IsIsolated v) ∨ (∃ a b, G.Adj a b ∧ s = {a, b}) := by
      intro s hs
      rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
      · left
        refine ⟨rfl, ⟨fun x => ?_⟩⟩
        have := hs.2 (Set.pairwise_singleton x G.Adj) (Set.empty_subset _)
        exact this rfl
      · right
        by_cases hall : ∀ w ∈ s, w = v
        · left
          have hsv : s = {v} := Set.eq_singleton_iff_unique_mem.mpr ⟨hv, hall⟩
          refine ⟨v, hsv, fun w hw => ?_⟩
          have hcl : G.IsClique {v, w} := by
            rw [SimpleGraph.isClique_pair]; intro _; exact hw
          have hsub := hs.2 hcl (by rw [hsv]; exact Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
          have hw' : w ∈ s := hsub (Set.mem_insert_of_mem _ rfl)
          have := hall w hw'
          subst this
          exact hw.ne rfl
        · right
          push Not at hall
          obtain ⟨w, hw, hwv⟩ := hall
          have hvw : G.Adj v w := hs.1 hv hw hwv.symm
          refine ⟨v, w, hvw, ?_⟩
          apply Set.Subset.antisymm
          · intro u hu
            by_contra hu'
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu'
            exact tri v w u hvw (hs.1 hv hu (Ne.symm hu'.1)) (hs.1 hw hu (Ne.symm hu'.2))
          · intro u hu
            rcases hu with rfl | rfl
            · exact hv
            · exact hw
    unfold UniformMaximalCliques
    constructor
    · intro hU
      by_contra hcon
      push Not at hcon
      obtain ⟨hne, v, hv⟩ := hcon
      obtain ⟨a, b, hab⟩ : ∃ a b, G.Adj a b := by
        by_contra h
        push Not at h
        apply hne
        ext a b
        simp [h a b]
      have m1 : Maximal G.IsClique {v} := by
        refine ⟨Set.pairwise_singleton _ _, fun t ht hsub u hu => ?_⟩
        by_contra hu'
        exact hv u (ht (hsub rfl) hu (Ne.symm hu'))
      have m2 : Maximal G.IsClique {a, b} := by
        refine ⟨SimpleGraph.isClique_pair.mpr (fun _ => hab), fun t ht hsub u hu => ?_⟩
        by_contra hu'
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu'
        exact tri a b u hab (ht (hsub (Set.mem_insert _ _)) hu (Ne.symm hu'.1))
          (ht (hsub (Set.mem_insert_of_mem _ rfl)) hu (Ne.symm hu'.2))
      have := hU _ _ m1 m2
      rw [Cardinal.mk_singleton, card2 a b hab.ne] at this
      exact absurd this (by norm_num)
    · rintro (hbot | hiso) s t hs ht
      · subst hbot
        rcases cls s hs with ⟨rfl, hE⟩ | ⟨v, rfl, -⟩ | ⟨a, b, hab, -⟩
        · rcases cls t ht with ⟨rfl, -⟩ | ⟨w, rfl, -⟩ | ⟨a, b, hab, -⟩
          · rfl
          · exact (hE.false w).elim
          · exact absurd hab (by simp)
        · rcases cls t ht with ⟨rfl, hE⟩ | ⟨w, rfl, -⟩ | ⟨a, b, hab, -⟩
          · exact (hE.false v).elim
          · rw [Cardinal.mk_singleton, Cardinal.mk_singleton]
          · exact absurd hab (by simp)
        · exact absurd hab (by simp)
      · rcases cls s hs with ⟨rfl, hE⟩ | ⟨v, rfl, hv⟩ | ⟨a, b, hab, rfl⟩
        · rcases cls t ht with ⟨rfl, -⟩ | ⟨w, rfl, -⟩ | ⟨c, d, -, rfl⟩
          · rfl
          · exact (hE.false w).elim
          · exact (hE.false c).elim
        · exact (hiso v hv).elim
        · rcases cls t ht with ⟨rfl, hE⟩ | ⟨w, rfl, hw⟩ | ⟨c, d, hcd, rfl⟩
          · exact (hE.false a).elim
          · exact (hiso w hw).elim
          · rw [card2 a b hab.ne, card2 c d hcd.ne]
  · -- part 3: the triangular prism
    let G : SimpleGraph (Fin 3 × Fin 2) :=
      { Adj := fun x y => x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2)
        symm := ⟨fun x y h => ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩⟩
        loopless := ⟨fun x h => h.1 rfl⟩ }
    refine ⟨G, ?_, ?_, ?_⟩
    · intro v
      have hn : G.neighborSet v = ↑(Finset.univ.filter
          (fun w : Fin 3 × Fin 2 => v ≠ w ∧ (v.1 = w.1 ∨ v.2 = w.2))) := by
        ext w; simp [G]
      rw [hn, Nat.card_coe_set_eq, Set.ncard_coe_finset]; clear hn
      revert v
      decide
    · intro v w
      refine ⟨{ toEquiv := Equiv.addRight (w - v), map_rel_iff' := ?_ }, ?_⟩
      · intro x y
        simp [G]
      · simp
    · intro hU
      have key1 : ∀ u : Fin 3 × Fin 2, ¬ (u = (0, 0) ∨ u = (1, 0) ∨ u = (2, 0)) →
          ¬ ((u ≠ (0, 0) ∧ (u.1 = 0 ∨ u.2 = 0)) ∧ (u ≠ (1, 0) ∧ (u.1 = 1 ∨ u.2 = 0)) ∧
            (u ≠ (2, 0) ∧ (u.1 = 2 ∨ u.2 = 0))) := by decide
      have key2 : ∀ u : Fin 3 × Fin 2, ¬ (u = (0, 0) ∨ u = (0, 1)) →
          ¬ ((u ≠ (0, 0) ∧ (u.1 = 0 ∨ u.2 = 0)) ∧ (u ≠ (0, 1) ∧ (u.1 = 0 ∨ u.2 = 1))) := by
        decide
      have m1 : Maximal G.IsClique {(0, 0), (1, 0), (2, 0)} := by
        refine ⟨?_, fun t ht hsub u hu => ?_⟩
        · intro x hx y hy hxy
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
            first | exact absurd rfl hxy | exact ⟨by decide, by decide⟩
        · by_contra hu'
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu'
          apply key1 u hu'
          simp only [not_or] at hu'
          exact ⟨ht hu (hsub (by simp)) hu'.1, ht hu (hsub (by simp)) hu'.2.1,
            ht hu (hsub (by simp)) hu'.2.2⟩
      have m2 : Maximal G.IsClique {(0, 0), (0, 1)} := by
        refine ⟨?_, fun t ht hsub u hu => ?_⟩
        · intro x hx y hy hxy
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
            first | exact absurd rfl hxy | exact ⟨by decide, by decide⟩
        · by_contra hu'
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu'
          apply key2 u hu'
          simp only [not_or] at hu'
          exact ⟨ht hu (hsub (by simp)) hu'.1, ht hu (hsub (by simp)) hu'.2⟩
      have := hU _ _ m1 m2
      rw [Cardinal.mk_insert (by simp), Cardinal.mk_insert (by simp), Cardinal.mk_singleton,
        Cardinal.mk_insert (by simp), Cardinal.mk_singleton] at this
      norm_num at this
