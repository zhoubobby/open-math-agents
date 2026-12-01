import OMAStatements.S_mo_84152
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_84152.main := by
  intro q a hq hna
  have : Fact q.Prime := ⟨hq⟩
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have key : ∀ k : ℕ, 0 < k → ¬ ∃ x y : ℚ, y ^ 2 = q * x ^ (2 * k) + a := by
    rintro k hk ⟨x, y, h⟩
    set m : ℤ := x.num with hm
    set d : ℤ := (x.den : ℤ) with hd
    have hd0 : (d : ℚ) ≠ 0 := by rw [hd]; exact_mod_cast x.den_nz
    have hxd : x * d = m := by rw [hm, hd]; push_cast; exact Rat.mul_den_eq_num x
    set r : ℚ := y * (d : ℚ) ^ k with hr
    have hr2 : r ^ 2 = ((q * m ^ (2 * k) + a * d ^ (2 * k) : ℤ) : ℚ) := by
      push_cast
      rw [hr, mul_pow, ← pow_mul, mul_comm k 2, h, ← hxd]
      ring
    have hden : r.den = 1 := by
      have h1 : (r ^ 2).den = 1 := by rw [hr2]; exact Rat.den_intCast _
      rw [Rat.den_pow] at h1
      have hpos := r.den_pos
      nlinarith
    set v : ℤ := r.num
    have hrv : r = v := (Rat.den_eq_one_iff r).mp hden |>.symm
    have hv : v ^ 2 = q * m ^ (2 * k) + a * d ^ (2 * k) := by
      have := hr2
      rw [hrv] at this
      exact_mod_cast this
    by_cases hqd : (q : ℤ) ∣ d
    · have hcop : Nat.Coprime m.natAbs x.den := x.reduced
      have hqm : ¬ (q : ℤ) ∣ m := by
        intro hqm
        have h1 : q ∣ m.natAbs := Int.natCast_dvd.mp hqm
        have h2 : q ∣ x.den := Int.natCast_dvd_natCast.mp hqd
        have := Nat.dvd_gcd h1 h2
        rw [hcop] at this
        exact hq.one_lt.ne' (Nat.dvd_one.mp this)
      have hqd2 : (q : ℤ) ^ 2 ∣ d ^ (2 * k) := by
        have : (q : ℤ) ^ 2 ∣ d ^ 2 := pow_dvd_pow_of_dvd hqd 2
        exact this.trans (pow_dvd_pow d (by omega))
      have hqv : (q : ℤ) ∣ v := by
        apply hqZ.dvd_of_dvd_pow (n := 2)
        rw [hv]
        exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right
          ((dvd_pow_self _ (by omega)).trans (pow_dvd_pow_of_dvd hqd _)) _)
      have hqv2 : (q : ℤ) ^ 2 ∣ v ^ 2 := pow_dvd_pow_of_dvd hqv 2
      have : (q : ℤ) ^ 2 ∣ q * m ^ (2 * k) := by
        have e : (q : ℤ) * m ^ (2 * k) = v ^ 2 - a * d ^ (2 * k) := by rw [hv]; ring
        rw [e]
        exact dvd_sub hqv2 (dvd_mul_of_dvd_right hqd2 _)
      rw [sq] at this
      have hqm2 : (q : ℤ) ∣ m ^ (2 * k) :=
        Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hq.ne_zero) this
      exact hqm (hqZ.dvd_of_dvd_pow hqm2)
    · apply hna
      have hdq : ((d : ℤ) : ZMod q) ≠ 0 := by
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hqd
      refine ⟨(v : ZMod q) * (((d : ℤ) : ZMod q) ^ k)⁻¹, ?_⟩
      have hvq := congrArg (fun t : ℤ => (t : ZMod q)) hv
      push_cast at hvq
      rw [ZMod.natCast_self, zero_mul, zero_add] at hvq
      rw [mul_pow, hvq, inv_pow, ← pow_mul, mul_comm k 2, mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hdq), mul_one]
  refine ⟨fun h => key 1 one_pos ?_, fun h => key 2 two_pos ?_⟩
  · obtain ⟨x, y, hxy⟩ := h; exact ⟨x, y, by simpa using hxy⟩
  · obtain ⟨x, y, hxy⟩ := h; exact ⟨x, y, by simpa using hxy⟩
