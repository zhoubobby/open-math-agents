import OMAStatements.S_mo_143308
import Mathlib

open OMA.S_mo_143308

theorem OMA.solution : type_of% @OMA.S_mo_143308.main := by
  intro m hm hev
  set x : ℕ → ℂ := fun i => if i = 0 then (2 - (m : ℂ)) / 2 else 1 with hx
  have x1 : ∀ i, i ≠ 0 → x i = 1 := fun i hi => by simp [hx, hi]
  have x0 : x 0 = (2 - (m : ℂ)) / 2 := by simp [hx]
  refine ⟨fun k hk => ?_, fun k hk => ?_, ?_, fun k hk => ?_, by simp⟩
  · rw [Finset.mem_Icc] at hk
    have h2k : 2 * k < m := by omega
    have hσ : ∀ j < m, ((2 * k + m - j) % m = 0 ↔ j = 2 * k) := by
      intro j hj
      constructor
      · intro h
        by_contra hne
        rcases lt_or_ge (2 * k + m - j) m with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt] at h; omega
        · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at h; omega
      · intro h; subst h
        rw [show 2 * k + m - 2 * k = m by omega, Nat.mod_self]
    have h0 : (0 : ℕ) ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    have h2 : 2 * k ∈ Finset.range m \ {0} := by
      simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton]; omega
    rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem h0, Finset.sum_eq_add_sum_sdiff_singleton_of_mem h2]
    have hrest : ∀ j ∈ (Finset.range m \ {0}) \ {2 * k},
        x j * x ((2 * k + m - j) % m) = 1 := by
      intro j hj
      simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at hj
      rw [x1 j hj.1.2, x1 _ (fun h => hj.2 ((hσ j hj.1.1).mp h)), mul_one]
    rw [Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : ((Finset.range m \ {0}) \ {2 * k}).card = m - 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr h2),
        Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr h0)]
      simp; omega
    rw [hcard]
    have e1 : (2 * k + m - 0) % m = 2 * k := by
      rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt h2k]
    have e2 : (2 * k + m - 2 * k) % m = 0 := by
      rw [show 2 * k + m - 2 * k = m by omega, Nat.mod_self]
    rw [e1, e2, x0, x1 (2 * k) (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  · rw [Finset.mem_Icc] at hk
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), x1 _ (by omega),
      x1 _ (by omega), mul_one]
  · rw [Nat.mod_eq_of_lt (by omega), x1 _ (by omega)]
  · rw [Finset.mem_Icc] at hk
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      x1 _ (by omega), x1 _ (by omega), x1 _ (by omega)]
    simp
