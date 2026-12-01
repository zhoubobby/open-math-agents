import OMAStatements.S_arxiv_2301_00962
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_00962.main := by
  intro p q hp hpq hcop a b ha hb c
  have hq : 0 < q := lt_trans hp hpq
  have hcopZ : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have hseteq : {m : ℕ × ℕ | (q * m.1 + p * m.2 : ℤ) = a * q + b * p + c * q * p} =
      {m : ℕ × ℕ | ∃ k : ℕ, (k : ℤ) ≤ c ∧ m = (a + k * p, b + (c.toNat - k) * q)} := by
    ext ⟨m1, m2⟩
    simp only [Set.mem_ofPred_eq, Prod.mk.injEq]
    constructor
    · intro h
      have h1 : (p : ℤ) ∣ ((m1 : ℤ) - a) * q := ⟨b + c * q - m2, by linear_combination h⟩
      have h2 : (q : ℤ) ∣ ((m2 : ℤ) - b) * p := ⟨a + c * p - m1, by linear_combination h⟩
      obtain ⟨k, hk⟩ := hcopZ.dvd_of_dvd_mul_right h1
      obtain ⟨j, hj⟩ := hcopZ.symm.dvd_of_dvd_mul_right h2
      have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
      have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
      have haZ : (a : ℤ) < p := by exact_mod_cast ha
      have hbZ : (b : ℤ) < q := by exact_mod_cast hb
      have hk0 : 0 ≤ k := by
        by_contra hneg
        push Not at hneg
        have : (p : ℤ) * k ≤ -p := by nlinarith
        have : (0 : ℤ) ≤ m1 := by positivity
        linarith
      have hj0 : 0 ≤ j := by
        by_contra hneg
        push Not at hneg
        have : (q : ℤ) * j ≤ -q := by nlinarith
        have : (0 : ℤ) ≤ m2 := by positivity
        linarith
      have hsum : k + j = c := by
        have hpq0 : ((p : ℤ) * q) ≠ 0 := by positivity
        apply mul_left_cancel₀ hpq0
        linear_combination h - q * hk - p * hj
      refine ⟨k.toNat, by omega, ?_, ?_⟩
      · have : (m1 : ℤ) = a + (k.toNat : ℤ) * p := by
          rw [Int.toNat_of_nonneg hk0]; linarith
        exact_mod_cast this
      · have hct : c.toNat - k.toNat = j.toNat := by omega
        rw [hct]
        have : (m2 : ℤ) = b + (j.toNat : ℤ) * q := by
          rw [Int.toNat_of_nonneg hj0]; linarith
        exact_mod_cast this
    · rintro ⟨k, hk, rfl, rfl⟩
      have hkc : k ≤ c.toNat := by omega
      have hc : ((c.toNat : ℕ) : ℤ) = c := Int.toNat_of_nonneg (by omega)
      push_cast [Nat.cast_sub hkc]
      rw [hc]
      ring
  refine ⟨hseteq, ?_⟩
  rw [hseteq]
  by_cases hc : c < 0
  · have hempty : {m : ℕ × ℕ | ∃ k : ℕ, (k : ℤ) ≤ c ∧ m = (a + k * p, b + (c.toNat - k) * q)} = ∅ := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨k, hk, _⟩
      omega
    rw [hempty, Set.ncard_empty]
    omega
  · push Not at hc
    have himg : {m : ℕ × ℕ | ∃ k : ℕ, (k : ℤ) ≤ c ∧ m = (a + k * p, b + (c.toNat - k) * q)} =
        (fun k : ℕ => (a + k * p, b + (c.toNat - k) * q)) '' (Finset.range (c.toNat + 1) : Set ℕ) := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_range, Set.mem_Iio]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨k, by omega, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨k, by omega, rfl⟩
    have hinj : Function.Injective (fun k : ℕ => (a + k * p, b + (c.toNat - k) * q)) := by
      intro k1 k2 h
      have := congrArg Prod.fst h
      simp only at this
      have := Nat.eq_of_mul_eq_mul_right hp (by omega : k1 * p = k2 * p)
      exact this
    rw [himg, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, Finset.card_range]
    push_cast
    rw [Int.toNat_of_nonneg hc]
    omega
