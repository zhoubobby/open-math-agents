import OMAStatements.S_mo_501696
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_501696.main := by
  intro h
  let W : Submodule ℚ (ℕ → ℚ) := Submodule.span ℚ (Set.range fun k => Pi.single k (1 : ℚ))
  have hfin : ∀ w ∈ W, {n | w n ≠ 0}.Finite := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      apply (Set.finite_singleton k).subset
      intro n hn
      rw [Set.mem_singleton_iff]
      by_contra hnk
      exact hn (by simp [Pi.single_apply, hnk])
    | zero => simp
    | add x y _ _ hx hy =>
      apply (hx.union hy).subset
      intro n hn
      by_contra hc
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
      exact hn (by simp [hc.1, hc.2])
    | smul a x _ hx =>
      apply hx.subset
      intro n hn
      by_contra hc
      simp only [Set.mem_ofPred_eq, not_not] at hc
      exact hn (by simp [hc])
  have hv : (fun _ => (1 : ℚ)) ∉ W := by
    intro hm
    have := hfin _ hm
    simp at this
    exact Set.infinite_univ this
  obtain ⟨f, hf, hW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
  obtain ⟨s, α, hα⟩ := h ℚ f
  have hzero : ∀ k, f (Pi.single k 1) = 0 := by
    intro k
    have hk : Pi.single k (1 : ℚ) ∈ W := Submodule.subset_span ⟨k, rfl⟩
    have : f (Pi.single k 1) ∈ W.map f := Submodule.mem_map_of_mem hk
    rw [hW] at this
    simpa using this
  have hαk : ∀ k ∈ s, α k = 0 := by
    intro k hk
    have e := hα (Pi.single k 1)
    rw [hzero k] at e
    rw [Finset.sum_eq_single k] at e
    · simpa using e.symm
    · intro j _ hjk; simp [Pi.single_apply, hjk]
    · intro hks; exact absurd hk hks
  apply hf
  rw [hα]
  exact Finset.sum_eq_zero fun k hk => by rw [hαk k hk, zero_mul]
