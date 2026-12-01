import OMAStatements.S_mo_378402
import Mathlib

open ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_mo_378402.main := by
  intro q k n hq hq4 hk4 hcop hodd hperf hndvd
  have hq2 : q % 2 = 1 := by omega
  have hqpos : 0 < q := hq.pos
  obtain ⟨hqk_odd, hn2_odd⟩ := Nat.odd_mul.mp hodd
  have hn_odd : Odd n := (Nat.odd_mul.mp (by rwa [sq] at hn2_odd)).1
  have hnpos : 0 < n := hn_odd.pos
  set s := sigma 1 (q ^ k) with hs
  set t := sigma 1 (n ^ 2) with ht
  have hmul : sigma 1 (q ^ k * n ^ 2) = s * t :=
    isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.pow k 2 hcop)
  have hst : s * t = 2 * (q ^ k * n ^ 2) := by rw [← hmul, hperf]
  have hsum : s = ∑ i ∈ Finset.range (k + 1), q ^ i := sigma_one_apply_prime_pow hq
  -- s = A * q + 1
  have hsA : s = (∑ i ∈ Finset.range k, q ^ i) * q + 1 := by
    rw [hsum, Finset.sum_range_succ', Finset.sum_mul]
    simp [pow_succ]
  have hcopqs : Nat.Coprime q s := by
    rw [hsA, Nat.coprime_mul_right_add_right]; exact Nat.coprime_one_right q
  have hcopqks : Nat.Coprime (q ^ k) s := Nat.Coprime.pow_left k hcopqs
  -- s is even
  have hseven : s % 2 = 0 := by
    rw [hsum, Finset.sum_nat_mod]
    have : ∀ i ∈ Finset.range (k + 1), q ^ i % 2 = 1 := by
      intro i _; rw [Nat.pow_mod, hq2, one_pow]; rfl
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    omega
  obtain ⟨u, hu⟩ : ∃ u, s = 2 * u := ⟨s / 2, by omega⟩
  -- q^k divides t
  have hqkt : q ^ k ∣ t := by
    have : q ^ k ∣ s * t := ⟨2 * n ^ 2, by rw [hst]; ring⟩
    exact hcopqks.dvd_of_dvd_mul_left this
  obtain ⟨t', ht'⟩ := hqkt
  have hst' : s * t' = 2 * n ^ 2 := by
    have hqk : 0 < q ^ k := pow_pos hqpos k
    have : q ^ k * (s * t') = q ^ k * (2 * n ^ 2) := by
      calc q ^ k * (s * t') = s * (q ^ k * t') := by ring
        _ = s * t := by rw [ht']
        _ = 2 * (q ^ k * n ^ 2) := hst
        _ = q ^ k * (2 * n ^ 2) := by ring
    exact Nat.eq_of_mul_eq_mul_left hqk this
  have hnt' : n ∣ t' := by
    have : n ∣ q ^ k * t' := ht' ▸ hndvd
    exact (Nat.Coprime.pow_left k hcop).symm.dvd_of_dvd_mul_left this
  obtain ⟨m, hm⟩ := hnt'
  have hum : u * m = n := by
    have : n * (2 * (u * m)) = n * (2 * n) := by
      calc n * (2 * (u * m)) = (2 * u) * (n * m) := by ring
        _ = s * t' := by rw [hu, hm]
        _ = 2 * n ^ 2 := hst'
        _ = n * (2 * n) := by ring
    have := Nat.eq_of_mul_eq_mul_left hnpos this
    omega
  have hm_odd : Odd m := Odd.of_dvd_nat hn_odd ⟨u, by rw [← hum]; ring⟩
  have htform : t = u * (q ^ k * m * m) := by
    rw [ht', hm, ← hum]; ring
  rw [hu, htform, show 2 * u = u * 2 by ring, Nat.gcd_mul_left]
  have h1 : Nat.gcd 2 (q ^ k * m * m) = 1 := by
    apply Nat.coprime_two_left.mpr
    exact (hqk_odd.mul hm_odd).mul hm_odd
  rw [h1, mul_one]
  omega
