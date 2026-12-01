import OMAStatements.S_arxiv_2006_10209
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_10209.main := by
  intro R _ c i x g h
  classical
  set G := ∑ k ∈ Finset.range (i + 1), g k with hG
  set H := ∑ k ∈ Finset.range (i + 1), h k with hH
  have hsum : ∀ I : Finset (Fin c),
      ∑ k ∈ Finset.range (i + 1), (g k - (I.card : R) * h k) = G - I.card * H := by
    intro I
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  simp_rw [hsum]
  rw [Finset.sum_comm' (t' := Finset.univ.filter (fun J : Finset (Fin c) => 2 ≤ J.card))
    (s' := fun J => J.powerset.filter Finset.Nonempty)]
  swap
  · intro I J
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
    tauto
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have hJ2 : 2 ≤ J.card := (Finset.mem_filter.mp hJ).2
  have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
  have split : ∀ f : Finset (Fin c) → ℤ,
      ∑ I ∈ J.powerset.filter Finset.Nonempty, f I = ∑ I ∈ J.powerset, f I - f ∅ := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not J.powerset Finset.Nonempty f]
    have : J.powerset.filter (fun I => ¬ I.Nonempty) = {∅} := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty,
        Finset.mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro rfl; exact ⟨Finset.empty_subset _, rfl⟩
    rw [this, Finset.sum_singleton]
    ring
  have A : ∑ I ∈ J.powerset.filter Finset.Nonempty, (-1 : ℤ) ^ I.card = -1 := by
    rw [split, Finset.sum_powerset_neg_one_pow_card_of_nonempty hJne]
    simp
  have B : ∑ I ∈ J.powerset.filter Finset.Nonempty, (-1 : ℤ) ^ I.card * I.card = 0 := by
    rw [split (fun I => (-1 : ℤ) ^ I.card * I.card),
      Finset.sum_powerset_apply_card (fun m => (-1 : ℤ) ^ m * m)]
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero, nsmul_eq_mul]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hJ2
    rw [hk, Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero]
    have e : ∀ m : ℕ, ((2 + k).choose (m + 1) : ℤ) * ((-1) ^ (m + 1) * ((m + 1 : ℕ) : ℤ)) =
        -(2 + k : ℤ) * ((-1) ^ m * ((1 + k).choose m : ℤ)) := by
      intro m
      have := Nat.add_one_mul_choose_eq (1 + k) m
      rw [show 1 + k + 1 = 2 + k by omega] at this
      have hz : ((2 + k : ℕ) : ℤ) * ((1 + k).choose m : ℤ) =
          ((2 + k).choose (m + 1) : ℤ) * ((m + 1 : ℕ) : ℤ) := by exact_mod_cast this
      push_cast at hz ⊢
      linear_combination ((-1 : ℤ) ^ m) * hz
    simp_rw [e]
    rw [← Finset.mul_sum, show 2 + k = (1 + k) + 1 by omega,
      Int.alternating_sum_range_choose_of_ne (by omega), mul_zero]
  have A' := congrArg (Int.cast : ℤ → R) A
  have B' := congrArg (Int.cast : ℤ → R) B
  push_cast at A' B'
  have hp : ∀ I ∈ J.powerset.filter Finset.Nonempty,
      (-1 : R) ^ (J.card - I.card) * x J * (G - I.card * H) =
        (-1 : R) ^ J.card * x J * (G * (-1) ^ I.card - H * ((-1) ^ I.card * I.card)) := by
    intro I hI
    have hIJ : I.card ≤ J.card :=
      Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1)
    have : (-1 : R) ^ J.card = (-1) ^ (J.card - I.card) * (-1) ^ I.card := by
      rw [← pow_add, Nat.sub_add_cancel hIJ]
    rw [this]
    have h2 : ((-1 : R) ^ I.card) * (-1) ^ I.card = 1 := by
      rw [← mul_pow]; simp
    linear_combination (-(-1 : R) ^ (J.card - I.card)) * x J * (G - I.card * H) * h2
  rw [Finset.sum_congr rfl hp, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, A', B']
  clear hsum split A B hp A' B' hJ hJne
  ring
