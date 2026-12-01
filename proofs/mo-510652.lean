import OMAStatements.S_mo_510652
import Mathlib

open Complex

theorem OMA.solution : type_of% @OMA.S_mo_510652.main := by
  intro n hn
  -- composite k ≥ 5 divides (k-1)!
  have hcomp : ∀ k : ℕ, 5 ≤ k → ¬ k.Prime → k ∣ (k - 1).factorial := by
    intro k hk hnp
    set m := k.minFac with hm
    have hmk : m < k := (Nat.not_prime_iff_minFac_lt (by omega)).mp hnp
    have hm2 : 2 ≤ m := (Nat.minFac_prime (by omega)).two_le
    have hmd : m ∣ k := Nat.minFac_dvd k
    set b := k / m with hb
    have hkb : k = m * b := (Nat.mul_div_cancel' hmd).symm
    have hmb : m ≤ b := Nat.minFac_le_div (by omega) hnp
    have hbk : b < k := by
      rw [hkb]; nlinarith
    rcases lt_or_eq_of_le hmb with hlt | heq
    · have h1 : m ∣ (b - 1).factorial := Nat.dvd_factorial (by omega) (by omega)
      have h2 : m * b ∣ b.factorial := by
        rw [← Nat.mul_factorial_pred (by omega : b ≠ 0), mul_comm b]
        exact mul_dvd_mul_right h1 b
      rw [hkb]
      exact dvd_trans h2 (Nat.factorial_dvd_factorial (by omega))
    · have hm3 : 3 ≤ m := by
        by_contra h
        have : m = 2 := by omega
        rw [hkb, ← heq, this] at hk
        omega
      have hmm : 2 * m + 1 ≤ m * m := by nlinarith
      have hk2 : 2 * m ≤ m * m - 1 := by omega
      have h1 : m ∣ (2 * m - 1).factorial := Nat.dvd_factorial (by omega) (by omega)
      have h2 : m * (2 * m) ∣ (2 * m).factorial := by
        rw [← Nat.mul_factorial_pred (by omega : 2 * m ≠ 0), mul_comm (2 * m)]
        exact mul_dvd_mul_right h1 _
      rw [hkb, ← heq]
      refine dvd_trans ?_ (dvd_trans h2 (Nat.factorial_dvd_factorial hk2))
      exact ⟨2, by ring⟩
  have h2pi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  have hterm : ∀ k : ℕ, 5 ≤ k →
      (exp (2 * Real.pi * I * ((k - 1).factorial : ℂ) / k) - 1) /
        (exp (-2 * Real.pi * I / k) - 1) = if k.Prime then 1 else 0 := by
    intro k hk
    have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    split_ifs with hp
    · have hw : ((k - 1).factorial : ZMod k) = -1 := by
        have := Fact.mk hp; exact ZMod.wilsons_lemma k
      have hdvd : k ∣ (k - 1).factorial + 1 := by
        rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [hw]; ring
      obtain ⟨q, hq⟩ := hdvd
      have hfac : ((k - 1).factorial : ℂ) = k * q - 1 := by
        have := congrArg (Nat.cast : ℕ → ℂ) hq; push_cast at this; linear_combination this
      have e : 2 * Real.pi * I * ((k - 1).factorial : ℂ) / k =
          (q : ℂ) * (2 * Real.pi * I) + (-2 * Real.pi * I / k) := by
        rw [hfac]; field_simp; ring
      have hD : exp (-2 * Real.pi * I / k) - 1 ≠ 0 := by
        intro h
        obtain ⟨j, hj⟩ := exp_eq_one_iff.mp (sub_eq_zero.mp h)
        have h3 : (j : ℂ) * k = -1 := by
          have := hj
          rw [div_eq_iff hk0] at this
          have h4 : (2 * (Real.pi : ℂ) * I) * ((j : ℂ) * k + 1) = 0 := by linear_combination -this
          rcases mul_eq_zero.mp h4 with h5 | h5
          · exact absurd h5 h2pi
          · linear_combination h5
        have h5 : j * (k : ℤ) = -1 := by exact_mod_cast h3
        have h6 : (k : ℤ) ∣ 1 := ⟨-j, by linarith⟩
        have h7 : (k : ℤ) ≤ 1 := Int.le_of_dvd one_pos h6
        omega
      rw [e, exp_add, exp_nat_mul_two_pi_mul_I, one_mul, div_self hD]
    · obtain ⟨q, hq⟩ := hcomp k hk hp
      have e : 2 * Real.pi * I * ((k - 1).factorial : ℂ) / k = (q : ℂ) * (2 * Real.pi * I) := by
        rw [hq]; push_cast; field_simp
      rw [e, exp_nat_mul_two_pi_mul_I, sub_self, zero_div]
  rw [Finset.sum_congr rfl (fun k hk => hterm k (Finset.mem_Icc.mp hk).1)]
  rw [Finset.sum_boole]
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hsplit : Finset.range (n + 1) = Finset.range 5 ∪ Finset.Icc 5 n := by
    ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range 5) (Finset.Icc 5 n) := by
    rw [Finset.disjoint_left]; intro x hx hx'
    simp only [Finset.mem_range, Finset.mem_Icc] at hx hx'; omega
  rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  have h5 : ((Finset.range 5).filter Nat.Prime).card = 2 := by decide
  rw [h5]
  push_cast
  ring
