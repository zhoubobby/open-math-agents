import OMAStatements.S_mo_484064
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_484064.main := by
  intro p hp
  have hp2 := hp.two_le
  have h2p : 2 ≤ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
  set N := 2 ^ p - 1 with hN
  have hN0 : N ≠ 0 := by omega
  have hN1 : N + 1 = 2 ^ p := by omega
  have hfac : ∀ q ∈ N.primeFactorsList, p + 1 ≤ q := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactorsList hq
    have hqd := Nat.dvd_of_mem_primeFactorsList hq
    haveI := Fact.mk hqp
    haveI := Fact.mk hp
    have hq2 : q ≠ 2 := by
      rintro rfl
      have : 2 ∣ 2 ^ p := dvd_pow_self 2 hp.ne_zero
      omega
    have hz : ((N : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff N q).mpr hqd
    have h1 : (2 : ZMod q) ^ p = 1 := by
      have e := congrArg (Nat.cast : ℕ → ZMod q) hN1
      push_cast at e
      rw [← e, hz, zero_add]
    have hne1 : (2 : ZMod q) ≠ 1 := by
      intro h
      have : (1 : ZMod q) + 1 = 1 + 0 := by rw [add_zero]; exact (one_add_one_eq_two).trans h
      exact one_ne_zero (add_left_cancel this)
    have hne0 : (2 : ZMod q) ≠ 0 := by
      intro h
      have : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at this
      have := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp this
      exact hq2 this
    have hord : orderOf (2 : ZMod q) = p := orderOf_eq_prime h1 hne1
    have hdvd := ZMod.orderOf_dvd_card_sub_one hne0
    rw [hord] at hdvd
    have hq1 : 0 < q - 1 := by have := hqp.two_le; omega
    have := Nat.le_of_dvd hq1 hdvd
    omega
  have hprod := Nat.prod_primeFactorsList hN0
  have hpow := List.pow_card_le_prod N.primeFactorsList (p + 1) hfac
  rw [hprod] at hpow
  rw [ArithmeticFunction.cardFactors_apply]
  set k := N.primeFactorsList.length
  have hreal : ((p : ℝ) + 1) ^ k ≤ (2 : ℝ) ^ p := by
    have : ((p + 1) ^ k : ℕ) ≤ 2 ^ p := by omega
    exact_mod_cast this
  have hlog : (k : ℝ) * Real.log ((p : ℝ) + 1) ≤ (p : ℝ) * Real.log 2 := by
    have := Real.log_le_log (by positivity) hreal
    rwa [Real.log_pow, Real.log_pow] at this
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hlogp : 0 < Real.log p := Real.log_pos (by linarith)
  have hmono : Real.log p ≤ Real.log ((p : ℝ) + 1) := Real.log_le_log (by linarith) (by linarith)
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  rw [le_div_iff₀ hlogp]
  have hk : (0 : ℝ) ≤ k := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hmono hk]
