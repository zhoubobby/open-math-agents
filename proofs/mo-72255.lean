import OMAStatements.S_mo_72255
import Mathlib

open Nat in
theorem OMA.solution : type_of% @OMA.S_mo_72255.main := by
  intro s hs
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  have hG : Real.Gamma ((m + 1 : ℕ) : ℝ) = (m ! : ℝ) := by
    rw [Nat.cast_succ, Real.Gamma_nat_eq_factorial]
  have hpi : Real.pi / 2 ≠ 0 := by positivity
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  unfold OMA.S_mo_72255.P
  rw [hG, Real.cos_eq_zero_iff]
  push_cast
  constructor
  · rintro ⟨k, hk⟩
    have h0 : ((m ! : ℝ) + 1) / ((m : ℝ) + 1) = 2 * k + 1 := by
      apply mul_left_cancel₀ hpi
      rw [hk]; ring
    rw [div_eq_iff hm1] at h0
    have hz : ((m ! : ℤ) + 1) = (2 * k + 1) * ((m : ℤ) + 1) := by exact_mod_cast h0
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp at hz; omega
    rw [Nat.prime_iff_fac_equiv_neg_one (by omega), Nat.add_sub_cancel]
    have hc := congrArg (fun t : ℤ => (t : ZMod (m + 1))) hz
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one, Int.cast_ofNat] at hc
    have hzero : ((m : ZMod (m + 1)) + 1) = 0 := by
      have := ZMod.natCast_self (m + 1)
      push_cast at this
      exact this
    rw [hzero, mul_zero] at hc
    linear_combination hc
  · intro hprime
    haveI : Fact (m + 1).Prime := ⟨hprime⟩
    have hw := ZMod.wilsons_lemma (p := m + 1)
    rw [Nat.add_sub_cancel] at hw
    have hdvd : (m + 1) ∣ m ! + 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [hw]; ring
    obtain ⟨q, hq⟩ := hdvd
    have hqodd : Odd q := by
      rcases Nat.lt_or_ge m 2 with hm | hm
      · have : m = 1 := by have := hprime.two_le; omega
        subst this
        have hq1 : q = 1 := by norm_num [Nat.factorial] at hq; omega
        rw [hq1]; exact odd_one
      · have h2 : 2 ∣ m ! := Nat.dvd_factorial (by norm_num) hm
        have hodd : Odd (m ! + 1) := by
          rcases h2 with ⟨r, hr⟩; exact ⟨r, by omega⟩
        rw [hq] at hodd
        exact (Nat.odd_mul.mp hodd).2
    obtain ⟨j, hj⟩ := hqodd
    refine ⟨j, ?_⟩
    have hq' : ((m ! : ℝ) + 1) = ((m : ℝ) + 1) * (2 * j + 1) := by
      have := congrArg (fun t : ℕ => (t : ℝ)) hq
      rw [hj] at this
      push_cast at this
      linarith
    rw [hq']
    field_simp
    push_cast
    ring
