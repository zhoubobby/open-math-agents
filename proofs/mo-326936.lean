import OMAStatements.S_mo_326936
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_326936.main := by
  intro V _ _ G _ w
  set M := Finset.univ.sup fun x => w x + ∑ u ∈ G.neighborFinset x, w u with hM
  have hMv : ∀ v, w v + ∑ u ∈ G.neighborFinset v, w u ≤ M := fun v =>
    Finset.le_sup (f := fun x => w x + ∑ u ∈ G.neighborFinset x, w u) (Finset.mem_univ v)
  have key : ∀ s : Finset V, ∃ c : V → Finset ℕ,
      (∀ v ∈ s, (c v).card = w v) ∧
      (∀ u ∈ s, ∀ v ∈ s, G.Adj u v → Disjoint (c u) (c v)) ∧
      (∀ v, c v ⊆ Finset.range M) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => ∅, by simp, by simp, fun _ => Finset.empty_subset _⟩
    | insert a s ha ih =>
      obtain ⟨c, hcard, hdisj, hsub⟩ := ih
      set used := (s.filter (fun u => G.Adj a u)).biUnion c with hused
      have hused_card : used.card ≤ ∑ u ∈ G.neighborFinset a, w u := by
        calc used.card ≤ ∑ u ∈ s.filter (fun u => G.Adj a u), (c u).card := Finset.card_biUnion_le
          _ = ∑ u ∈ s.filter (fun u => G.Adj a u), w u := by
              apply Finset.sum_congr rfl; intro u hu
              exact hcard u (Finset.mem_filter.mp hu).1
          _ ≤ ∑ u ∈ G.neighborFinset a, w u := by
              apply Finset.sum_le_sum_of_subset
              intro u hu
              rw [SimpleGraph.mem_neighborFinset]
              exact (Finset.mem_filter.mp hu).2
      have havail : w a ≤ (Finset.range M \ used).card := by
        have h1 := Finset.le_card_sdiff used (Finset.range M)
        rw [Finset.card_range] at h1
        have := hMv a
        omega
      obtain ⟨T, hT, hTcard⟩ := Finset.exists_subset_card_eq havail
      classical
      refine ⟨Function.update c a T, ?_, ?_, ?_⟩
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · rw [Function.update_self]; exact hTcard
        · have : v ≠ a := fun h => ha (h ▸ hv)
          rw [Function.update_of_ne this]; exact hcard v hv
      · have hTu : ∀ u ∈ s, G.Adj a u → Disjoint T (c u) := by
          intro u hu hadj
          rw [Finset.disjoint_left]
          intro x hxT hxu
          have := (Finset.mem_sdiff.mp (hT hxT)).2
          apply this
          rw [hused, Finset.mem_biUnion]
          exact ⟨u, Finset.mem_filter.mpr ⟨hu, hadj⟩, hxu⟩
        intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with rfl | hu' <;> rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact absurd huv (G.irrefl)
        · have : v ≠ u := fun h => ha (h ▸ hv')
          rw [Function.update_self, Function.update_of_ne this]
          exact hTu v hv' huv
        · have : u ≠ v := fun h => ha (h ▸ hu')
          rw [Function.update_self, Function.update_of_ne this]
          exact (hTu u hu' huv.symm).symm
        · have h1 : u ≠ a := fun h => ha (h ▸ hu')
          have h2 : v ≠ a := fun h => ha (h ▸ hv')
          rw [Function.update_of_ne h1, Function.update_of_ne h2]
          exact hdisj u hu' v hv' huv
      · intro v
        by_cases hv : v = a
        · subst hv; rw [Function.update_self]
          exact fun x hx => (Finset.mem_sdiff.mp (hT hx)).1
        · rw [Function.update_of_ne hv]; exact hsub v
  obtain ⟨c, h1, h2, h3⟩ := key Finset.univ
  exact ⟨c, fun v => h1 v (Finset.mem_univ v), fun u v huv => h2 u (Finset.mem_univ u) v
    (Finset.mem_univ v) huv, h3⟩
