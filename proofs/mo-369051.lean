import OMAStatements.S_mo_369051
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_369051.main := by
  intro n k E hE
  classical
  refine ⟨fun i => ?_, ?_⟩
  · have hmaps : ∀ e ∈ E.filter (fun e => i ∈ e),
        e.erase i ∈ (Finset.univ.erase i).powersetCard (k - 1) := by
      intro e he
      rw [Finset.mem_filter] at he
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.erase_subset_erase _ (Finset.subset_univ _), ?_⟩
      rw [Finset.card_erase_of_mem he.2, hE e he.1]
    have hinj : Set.InjOn (fun e : Finset (Fin n) => e.erase i)
        (E.filter (fun e => i ∈ e) : Set (Finset (Fin n))) := by
      intro e he e' he' h
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at he he'
      rw [← Finset.insert_erase he.2, ← Finset.insert_erase he'.2]
      simp only at h
      rw [h]
    have := Finset.card_le_card_of_injOn _ hmaps hinj
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin] at this
    exact this
  · have : ∑ i : Fin n, (E.filter (fun e => i ∈ e)).card = k * E.card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      rw [Finset.card_eq_sum_ones, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [mul_one, ← hE e he, Finset.card_eq_sum_ones, Finset.sum_ite_mem, Finset.univ_inter]
    rw [this]
    exact dvd_mul_right _ _
