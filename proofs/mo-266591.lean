import OMAStatements.S_mo_266591
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_266591.main := by
  classical
  intro V _ _ G _ D v hdeg hreach
  let L : ℕ → Finset V := fun i =>
    Finset.univ.filter (fun w => ∃ p : G.Walk v w, p.length = i)
  have hL0 : (L 0).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    obtain ⟨p, hp⟩ := ha
    obtain ⟨r, hr⟩ := hb
    rw [← SimpleGraph.Walk.eq_of_length_eq_zero hp, ← SimpleGraph.Walk.eq_of_length_eq_zero hr]
  have hstep : ∀ i, L (i + 1) ⊆ (L i).biUnion (fun u => G.neighborFinset u) := by
    intro i w hw
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨p, hp⟩ := hw
    have hrev : p.reverse.length = i + 1 := by rw [SimpleGraph.Walk.length_reverse, hp]
    generalize p.reverse = r at hrev
    cases r with
    | nil => simp at hrev
    | @cons _ u _ h q =>
      simp only [SimpleGraph.Walk.length_cons, add_left_inj] at hrev
      rw [Finset.mem_biUnion]
      refine ⟨u, ?_, ?_⟩
      · simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨q.reverse, by rw [SimpleGraph.Walk.length_reverse, hrev]⟩
      · rw [SimpleGraph.mem_neighborFinset]
        exact h.symm
  have hcard : ∀ i, (L i).card ≤ 3 ^ i := by
    intro i
    induction i with
    | zero => simpa using hL0
    | succ i ih =>
      calc (L (i + 1)).card ≤ ((L i).biUnion (fun u => G.neighborFinset u)).card :=
            Finset.card_le_card (hstep i)
        _ ≤ ∑ u ∈ L i, (G.neighborFinset u).card := Finset.card_biUnion_le
        _ ≤ ∑ u ∈ L i, 3 := by
            apply Finset.sum_le_sum
            intro u _
            rw [SimpleGraph.card_neighborFinset_eq_degree]
            exact hdeg u
        _ = 3 * (L i).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ 3 ^ (i + 1) := by rw [pow_succ]; omega
  have hcover : (Finset.univ : Finset V) ⊆ (Finset.range (D + 1)).biUnion L := by
    intro w _
    obtain ⟨p, hp⟩ := hreach w
    rw [Finset.mem_biUnion]
    refine ⟨p.length, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨p, rfl⟩
  calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
    _ ≤ ((Finset.range (D + 1)).biUnion L).card := Finset.card_le_card hcover
    _ ≤ ∑ i ∈ Finset.range (D + 1), (L i).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Finset.range (D + 1), 3 ^ i := Finset.sum_le_sum (fun i _ => hcard i)
