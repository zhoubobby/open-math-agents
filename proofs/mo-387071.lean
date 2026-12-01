import OMAStatements.S_mo_387071
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_387071.main := by
  -- number theory: n ∣ 2^n - 1 forces n = 1
  have nt : ∀ n : ℕ, 0 < n → n ∣ 2 ^ n - 1 → n = 1 := by
    intro n hn hdvd
    by_contra hne
    have hn2 : n ≠ 1 := hne
    set p := n.minFac with hpdef
    have hp : p.Prime := Nat.minFac_prime hn2
    have hpn : p ∣ n := Nat.minFac_dvd n
    have hp2 : p ∣ 2 ^ n - 1 := hpn.trans hdvd
    have := Fact.mk hp
    have hpow : (2 : ZMod p) ^ n = 1 := by
      have h0 : ((2 ^ n - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hp2
      rw [Nat.cast_sub (Nat.one_le_two_pow), sub_eq_zero] at h0
      simpa using h0
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h
      rw [h, zero_pow hn.ne'] at hpow
      exact zero_ne_one hpow
    have hferm : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
    have hcop : Nat.Coprime n (p - 1) := by
      by_contra hc
      obtain ⟨q, hq, hqd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      have h1 : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hqd.1
      have h2 : q ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) hqd.2
      have := hp.two_le
      omega
    have ho1 : orderOf (2 : ZMod p) ∣ n := orderOf_dvd_of_pow_eq_one hpow
    have ho2 : orderOf (2 : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hferm
    have ho : orderOf (2 : ZMod p) = 1 := by
      have := Nat.dvd_gcd ho1 ho2
      rw [hcop] at this
      exact Nat.dvd_one.mp this
    rw [orderOf_eq_one_iff] at ho
    have h1 : (1 : ZMod p) = 0 := by
      have := congrArg (fun t : ZMod p => t - 1) ho
      norm_num at this
    exact one_ne_zero h1
  intro G _ _ a b h
  set c := b⁻¹ * a * b with hc
  have hk : ∀ k : ℕ, c ^ k * a * (c ^ k)⁻¹ = a ^ (2 ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc c ^ (k + 1) * a * (c ^ (k + 1))⁻¹ = c * (c ^ k * a * (c ^ k)⁻¹) * c⁻¹ := by group
        _ = c * a ^ (2 ^ k) * c⁻¹ := by rw [ih]
        _ = (c * a * c⁻¹) ^ (2 ^ k) := by rw [conj_pow]
        _ = a ^ (2 ^ (k + 1)) := by rw [h, ← pow_mul, pow_succ, mul_comm]
  have hn : 0 < orderOf a := orderOf_pos a
  have hcn : c ^ orderOf a = 1 := by
    have : c ^ orderOf a = b⁻¹ * a ^ orderOf a * b := by
      have := conj_pow (a := b⁻¹) (b := a) (i := orderOf a)
      rw [inv_inv] at this
      exact this
    rw [this, pow_orderOf_eq_one]; group
  have ha : a ^ (2 ^ orderOf a) = a := by
    have := hk (orderOf a)
    rw [hcn] at this
    simpa using this.symm
  have ha1 : a ^ (2 ^ orderOf a - 1) = 1 := by
    have e := pow_sub_one_mul (pow_ne_zero (orderOf a) (two_ne_zero)) a
    rw [ha] at e
    exact mul_eq_right.mp e
  have hord := nt _ hn (orderOf_dvd_of_pow_eq_one ha1)
  have hone : a = 1 := orderOf_eq_one_iff.mp hord
  refine ⟨hone, fun htop => ?_⟩
  rw [isCyclic_iff_exists_zpowers_eq_top]
  refine ⟨b, ?_⟩
  rw [Subgroup.zpowers_eq_closure, ← htop, hone]
  rw [Set.insert_eq, Subgroup.closure_union]
  simp
