import OMAStatements.S_mo_175836
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_175836.main := by
  intro n q K m x hq hK hx hN a ha b
  obtain ⟨N0, hN0pos, hN0K, hN0⟩ := hN
  have hq0 : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqm : (0 : ℚ) < (q : ℚ) ^ m := pow_pos hq0 m
  have hden : ∀ i, (x i).den ≤ K := fun i => le_trans (Nat.le_of_dvd hN0pos (hN0 i)) hN0K
  have hKq : (2 * (K : ℚ) ^ 2) < (q : ℚ) ^ m := by exact_mod_cast hK
  have hbx : ∀ i, b i ≤ x i ∧ x i < b i + 1 / (q : ℚ) ^ m := by
    intro i
    have h1 := Int.floor_le ((q : ℚ) ^ m * x i)
    have h2 := Int.lt_floor_add_one ((q : ℚ) ^ m * x i)
    rw [← ha i] at h1 h2
    show (a i : ℚ) / (q : ℚ) ^ m ≤ x i ∧ x i < (a i : ℚ) / (q : ℚ) ^ m + 1 / (q : ℚ) ^ m
    constructor
    · rw [div_le_iff₀ hqm]; linarith
    · rw [← add_div, lt_div_iff₀ hqm]; linarith
  have hsmall : ∀ i, 1 / (q : ℚ) ^ m < 1 / (2 * ((x i).den : ℚ) ^ 2) := by
    intro i
    have hd : ((x i).den : ℚ) ≤ K := by exact_mod_cast hden i
    have hd0 : (0 : ℚ) < (x i).den := by exact_mod_cast (x i).den_pos
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith
  refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨hb1, hb2⟩ := hbx i
    have h5 : |b i - x i| < 1 / (2 * ((x i).den : ℚ) ^ 2) := by
      rw [abs_sub_lt_iff]; constructor <;> linarith [hsmall i]
    have h6 := (Rat.cast_strictMono (K := ℝ)) h5
    push_cast at h6
    obtain ⟨j, hj⟩ := Real.exists_rat_eq_convergent h6
    exact ⟨j, hj.symm⟩
  · intro r hr hr1 hr2
    obtain ⟨hb1, hb2⟩ := hbx i
    by_contra hne
    have hrd0 : (0 : ℚ) < r.den := by exact_mod_cast r.den_pos
    have hxd0 : (0 : ℚ) < (x i).den := by exact_mod_cast (x i).den_pos
    have hrK : (r.den : ℚ) ≤ K := by exact_mod_cast hr
    have hxK : ((x i).den : ℚ) ≤ K := by exact_mod_cast hden i
    have key : (r - x i) * (r.den * (x i).den) = ((r.num * (x i).den - (x i).num * r.den : ℤ) : ℚ) := by
      have e1 : r * r.den = r.num := Rat.mul_den_eq_num r
      have e2 : x i * (x i).den = (x i).num := Rat.mul_den_eq_num (x i)
      push_cast
      linear_combination ((x i).den : ℚ) * e1 - (r.den : ℚ) * e2
    have hz : (r.num * (x i).den - (x i).num * r.den : ℤ) ≠ 0 := by
      intro hz0
      apply hne
      have : (r - x i) * (r.den * (x i).den) = 0 := by rw [key, hz0]; simp
      have hpos : (r.den : ℚ) * (x i).den ≠ 0 := by positivity
      have := (mul_eq_zero.mp this).resolve_right hpos
      linarith
    have habs : (1 : ℚ) ≤ |(r - x i) * (r.den * (x i).den)| := by
      rw [key]
      have : (1 : ℤ) ≤ |r.num * (x i).den - (x i).num * r.den| := Int.one_le_abs hz
      exact_mod_cast this
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < r.den * (x i).den)] at habs
    have hdiff : |r - x i| < 1 / (q : ℚ) ^ m := by
      rw [abs_sub_lt_iff]; constructor <;> linarith
    have hprod : (r.den : ℚ) * (x i).den ≤ K ^ 2 := by nlinarith
    have hlt : |r - x i| * (r.den * (x i).den) < 1 / (q : ℚ) ^ m * K ^ 2 := by
      calc |r - x i| * (r.den * (x i).den) ≤ |r - x i| * K ^ 2 :=
            mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
        _ < 1 / (q : ℚ) ^ m * K ^ 2 := by
            apply mul_lt_mul_of_pos_right hdiff
            have : (0 : ℚ) < K := lt_of_lt_of_le hrd0 hrK
            positivity
    have hfin : 1 / (q : ℚ) ^ m * K ^ 2 < 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_one hqm]
      nlinarith
    linarith
  · intro N
    have hdvdN0 : N ∣ N0 := Finset.lcm_dvd fun i _ => hN0 i
    refine ⟨Nat.pos_of_ne_zero ?_, le_trans (Nat.le_of_dvd hN0pos hdvdN0) hN0K,
      fun i => Finset.dvd_lcm (Finset.mem_univ i), fun M hM => Finset.lcm_dvd fun i _ => hM i⟩
    intro h0
    rw [h0, zero_dvd_iff] at hdvdN0
    omega
