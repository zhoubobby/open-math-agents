import OMAStatements.S_mo_202788
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_202788.main := by
  intro F _ _ q hq
  have hq0 : q ≠ 0 := by
    rintro rfl
    have : Fintype.card F = 1 := by simpa using hq
    have h2 := Fintype.one_lt_card (α := F)
    omega
  have h2 : (2 : F) = 0 := by
    have hc := FiniteField.cast_card_eq_zero F
    rw [hq] at hc
    push_cast at hc
    exact pow_eq_zero_iff hq0 |>.mp hc
  have : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by exact_mod_cast h2)
  have hadd2 : ∀ x y : F, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
    linear_combination (x * y) * h2
  have hadd : ∀ x y : F, (x + y) ^ 4 + (x + y) ^ 2 + (x + y)
      = (x ^ 4 + x ^ 2 + x) + (y ^ 4 + y ^ 2 + y) := by
    intro x y
    have h4 : (x + y) ^ 4 = x ^ 4 + y ^ 4 := by
      linear_combination (2 * x ^ 3 * y + 3 * x ^ 2 * y ^ 2 + 2 * x * y ^ 3) * h2
    rw [h4, hadd2]; ring
  refine ⟨hadd, ?_⟩
  intro h3
  have hker : ∀ z : F, z ^ 4 + z ^ 2 + z = 0 → z = 0 := by
    intro z hz
    by_contra hz0
    have hz3 : z ^ 3 = z + 1 := by
      have : z * (z ^ 3 + z + 1) = 0 := by linear_combination hz
      have h' := (mul_eq_zero.mp this).resolve_left hz0
      linear_combination h' - (z + 1) * h2
    have h2z : 2 * z = 0 := by rw [h2, zero_mul]
    have hz7 : z ^ 7 = 1 := by
      linear_combination (z ^ 4 + z ^ 2 + z + 1) * hz3 + (z ^ 2 + z) * h2
    have hz1 : z ≠ 1 := by
      intro h1
      rw [h1] at hz3
      have : (1 : F) = 0 := by linear_combination -hz3
      exact one_ne_zero this
    let u : Fˣ := Units.mk0 z hz0
    have hu7 : u ^ 7 = 1 := by
      ext; simp [u, hz7]
    have hu1 : u ≠ 1 := by
      intro h; apply hz1; simpa [u] using congrArg Units.val h
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    classical
    have hord : orderOf u = 7 := orderOf_eq_prime hu7 hu1
    have hdvd : 7 ∣ Fintype.card Fˣ := hord ▸ orderOf_dvd_card
    rw [Fintype.card_units, hq] at hdvd
    apply h3
    have hmod : 2 ^ q % 7 = 2 ^ (q % 3) % 7 := by
      conv_lhs => rw [← Nat.div_add_mod q 3, pow_add, pow_mul]
      rw [Nat.mul_mod, Nat.pow_mod]
      norm_num
    have hr : q % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have h1le : 1 ≤ 2 ^ q := Nat.one_le_two_pow
    interval_cases hq3 : q % 3
    · exact Nat.dvd_of_mod_eq_zero hq3
    · exfalso; norm_num at hmod; omega
    · exfalso; norm_num at hmod; omega
  rw [← Finite.injective_iff_bijective]
  intro x y hxy
  simp only at hxy
  have hs := hker (x + y) (by
    rw [hadd, hxy]
    linear_combination (y ^ 4 + y ^ 2 + y) * h2)
  linear_combination hs - y * h2
