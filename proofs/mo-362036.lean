import OMAStatements.S_mo_362036
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_362036.main := by
  intro k
  constructor
  · rintro ⟨f, hcard, hU⟩
    let F : Fin k → Fin 16 → Fin 16 → ℕ := fun d p q => if (p ≠ q ∧ f d p = f d q) then 1 else 0
    have h1 : ∀ p q : Fin 16, (∑ d : Fin k, F d p q) = if p ≠ q then 1 else 0 := by
      intro p q
      simp only [F]
      rw [Finset.sum_boole, Nat.cast_id]
      split_ifs with hpq
      · obtain ⟨d0, hd0, huniq⟩ := hU p q hpq
        rw [Finset.card_eq_one]
        refine ⟨d0, ?_⟩
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨_, h⟩; exact huniq d h
        · rintro rfl; exact ⟨hpq, hd0⟩
      · simp [hpq]
    have h2 : ∀ d p, (∑ q : Fin 16, F d p q) = 3 := by
      intro d p
      simp only [F]
      rw [Finset.sum_boole, Nat.cast_id]
      have he : (Finset.univ.filter (fun q => p ≠ q ∧ f d p = f d q)) =
          (Finset.univ.filter (fun q => f d q = f d p)).erase p := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 h.symm, h2.symm⟩
        · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 h.symm, h2.symm⟩
      rw [he, Finset.card_erase_of_mem (by simp), hcard d (f d p)]
    have e : ∑ d : Fin k, ∑ p : Fin 16, ∑ q : Fin 16, F d p q =
        ∑ p : Fin 16, ∑ q : Fin 16, ∑ d : Fin k, F d p q := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun p _ => Finset.sum_comm)
    simp only [h1, h2] at e
    have h240 : (∑ p : Fin 16, ∑ q : Fin 16, if p ≠ q then 1 else 0) = 240 := by decide
    rw [h240] at e
    simp at e
    omega
  · rintro rfl
    let M : Fin 5 → Fin 16 → Fin 4 := ![![0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3], ![0, 1, 2, 3, 1, 0, 3, 2, 2, 3, 0, 1, 3, 2, 1, 0], ![0, 2, 3, 1, 1, 3, 2, 0, 2, 0, 1, 3, 3, 1, 0, 2], ![0, 3, 1, 2, 1, 2, 0, 3, 2, 1, 3, 0, 3, 0, 2, 1], ![0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3]]
    refine ⟨M, ?_, ?_⟩
    · decide +kernel
    · have hc : ∀ p q : Fin 16, p ≠ q →
          (Finset.univ.filter (fun d : Fin 5 => M d p = M d q)).card = 1 := by decide +kernel
      intro p q hpq
      obtain ⟨d, hd⟩ := Finset.card_eq_one.mp (hc p q hpq)
      refine ⟨d, ?_, ?_⟩
      · have : d ∈ Finset.univ.filter (fun d : Fin 5 => M d p = M d q) := by
          rw [hd]; exact Finset.mem_singleton_self d
        simpa using this
      · intro y hy
        have : y ∈ Finset.univ.filter (fun d : Fin 5 => M d p = M d q) := by simp [hy]
        rw [hd] at this
        simpa using this
