import OMAStatements.S_mo_421897
import Mathlib

open OMA.S_mo_421897 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_421897.main := by
  intro n k r
  classical
  let U : Finset (Equiv.Perm (Fin n)) → Finset (Fin n × Fin n) := fun S =>
    (pairs n).filter (fun ab => ∀ p ∈ S, k < gap p ab.1 ab.2)
  have hUsub : ∀ S, U S ⊆ pairs n := fun S => filter_subset _ _
  have fact1 : ∀ T ⊆ pairs n, ∀ S : Finset (Equiv.Perm (Fin n)),
      S ⊆ avoiding k T ↔ T ⊆ U S := by
    intro T hT S
    constructor
    · intro h ab hab
      simp only [U, mem_filter]
      refine ⟨hT hab, fun p hp => ?_⟩
      have := h hp
      simp only [avoiding, mem_filter, mem_univ, true_and] at this
      exact this ab hab
    · intro h p hp
      simp only [avoiding, mem_filter, mem_univ, true_and]
      intro ab hab
      have := h hab
      simp only [U, mem_filter] at this
      exact this.2 p hp
  have hA : ∀ T ∈ (pairs n).powerset, (((avoiding k T).card.choose r : ℕ) : ℤ) =
      ∑ S ∈ (univ : Finset (Equiv.Perm (Fin n))).powersetCard r,
        if T ⊆ U S then (1 : ℤ) else 0 := by
    intro T hT
    rw [mem_powerset] at hT
    rw [← card_powersetCard, sum_boole]
    congr 2
    ext S
    simp only [mem_powersetCard, mem_filter, subset_univ, true_and]
    rw [fact1 T hT S]
    tauto
  have hcount : coverCount n k r =
      (((univ : Finset (Equiv.Perm (Fin n))).powersetCard r).filter (fun S => U S = ∅)).card := by
    unfold coverCount
    rw [sum_congr rfl fun T hT => by rw [hA T hT]]
    simp_rw [mul_sum]
    rw [sum_comm]
    rw [card_eq_sum_ones, sum_filter]
    push_cast
    refine sum_congr rfl fun S _ => ?_
    have : ∑ T ∈ (pairs n).powerset, (-1 : ℤ) ^ T.card * (if T ⊆ U S then 1 else 0) =
        ∑ T ∈ (U S).powerset, (-1 : ℤ) ^ T.card := by
      simp_rw [mul_ite, mul_one, mul_zero]
      rw [← sum_filter]
      congr 1
      ext T
      simp only [mem_filter, mem_powerset]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨h.trans (hUsub S), h⟩
    rw [this, sum_powerset_neg_one_pow_card]
  have hcov : ∀ S, covers k S ↔ U S = ∅ := by
    intro S
    simp only [covers, U, filter_eq_empty_iff]
    constructor
    · intro h ab hab hall
      obtain ⟨p, hp, hg⟩ := h ab hab
      exact absurd (hall p hp) (not_lt.mpr hg)
    · intro h ab hab
      have := h hab
      push Not at this
      exact this
  rw [hcount]
  constructor
  · intro hpos
    have : (((univ : Finset (Equiv.Perm (Fin n))).powersetCard r).filter
        (fun S => U S = ∅)).Nonempty := by
      rw [← card_pos]; exact_mod_cast hpos
    obtain ⟨S, hS⟩ := this
    simp only [mem_filter, mem_powersetCard] at hS
    exact ⟨S, hS.1.2, (hcov S).mpr hS.2⟩
  · rintro ⟨S, hS, hc⟩
    have : S ∈ ((univ : Finset (Equiv.Perm (Fin n))).powersetCard r).filter
        (fun S => U S = ∅) := by
      simp only [mem_filter, mem_powersetCard]
      exact ⟨⟨subset_univ _, hS⟩, (hcov S).mp hc⟩
    exact_mod_cast card_pos.mpr ⟨S, this⟩
