import OMAStatements.S_mo_510372
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_510372.main := by
  have L : ∀ (c : ℤ) (n : ℕ), 2 * |c| < ((2 ^ n : ℕ) : ℤ) →
      OMA.S_mo_510372.centered n (c : OMA.S_mo_510372.Cyclic n) = c := by
    intro c n hc
    unfold OMA.S_mo_510372.centered
    rw [ZMod.val_intCast]
    set N : ℤ := ((2 ^ n : ℕ) : ℤ) with hN
    have hNpos : 0 < N := by rw [hN]; positivity
    by_cases h0 : 0 ≤ c
    · have : c % N = c := Int.emod_eq_of_lt h0 (by rw [abs_of_nonneg h0] at hc; omega)
      rw [this, if_pos (by rw [abs_of_nonneg h0] at hc; omega)]
    · push Not at h0
      have habs : |c| = -c := abs_of_neg h0
      have : c % N = c + N := by
        rw [← Int.add_emod_right]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [this, if_neg (by omega)]
      ring
  refine ⟨?_, ?_⟩
  · intro a b
    filter_upwards [eventually_gt_atTop (2 * (|a| + |b|)).toNat] with n hn0
    have hn : 2 * (|a| + |b|) < ((2 ^ n : ℕ) : ℤ) := by
      have h2 : ((n : ℕ) : ℤ) < ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast Nat.lt_two_pow_self
      have h3 := Int.self_le_toNat (2 * (|a| + |b|))
      have h4 : (((2 * (|a| + |b|)).toNat : ℕ) : ℤ) < (n : ℤ) := by exact_mod_cast hn0
      linarith
    have ha : 2 * |a| < ((2 ^ n : ℕ) : ℤ) := by
      have := abs_nonneg b; linarith
    have hb : 2 * |b| < ((2 ^ n : ℕ) : ℤ) := by
      have := abs_nonneg a; linarith
    have hab : 2 * |a + b| < ((2 ^ n : ℕ) : ℤ) := by
      have := abs_add_le a b; linarith
    refine ⟨L a n ha, L b n hb, ?_⟩
    rw [← Int.cast_add]
    exact L (a + b) n hab
  · have key : ∀ t : ℝ, Tendsto (fun n : ℕ => ZMod.toAddCircle
        (((⌊t * 2 ^ n⌋ : ℤ)) : ZMod (2 ^ n))) atTop (𝓝 (t : UnitAddCircle)) := by
      intro t
      simp_rw [ZMod.toAddCircle_intCast]
      have hr : Tendsto (fun n : ℕ => ((⌊t * 2 ^ n⌋ : ℤ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) atTop (𝓝 t) := by
        have hlow : Tendsto (fun n : ℕ => t - (1 / 2 : ℝ) ^ n) atTop (𝓝 t) := by
          have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
            (by norm_num) (by norm_num)).const_sub t
          simpa using this
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds ?_ ?_
        · intro n
          have hp : (0 : ℝ) < 2 ^ n := by positivity
          simp only [Nat.cast_pow, Nat.cast_ofNat]
          rw [le_div_iff₀ hp]
          have := Int.lt_floor_add_one (t * 2 ^ n)
          have e : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by
            rw [← mul_pow]; norm_num
          nlinarith
        · intro n
          have hp : (0 : ℝ) < 2 ^ n := by positivity
          simp only [Nat.cast_pow, Nat.cast_ofNat]
          rw [div_le_iff₀ hp]
          exact Int.floor_le _
      exact ((AddCircle.continuous_mk' (1 : ℝ)).tendsto t).comp hr
    intro x y
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨t', rfl⟩ := QuotientAddGroup.mk_surjective y
    refine ⟨fun n => ((⌊t * 2 ^ n⌋ : ℤ) : ZMod (2 ^ n)),
      fun n => ((⌊t' * 2 ^ n⌋ : ℤ) : ZMod (2 ^ n)), key t, key t', ?_, ?_⟩
    · simp_rw [map_add]
      exact (key t).add (key t')
    · intro a
      have e : ∀ n : ℕ, OMA.S_mo_510372.pairing n (a : OMA.S_mo_510372.Cyclic n)
          (((⌊t * 2 ^ n⌋ : ℤ)) : ZMod (2 ^ n)) =
          a • ZMod.toAddCircle (((⌊t * 2 ^ n⌋ : ℤ)) : ZMod (2 ^ n)) := by
        intro n
        unfold OMA.S_mo_510372.pairing
        rw [← map_zsmul, zsmul_eq_mul]
      simp_rw [e]
      exact ((continuous_zsmul a).tendsto _).comp (key t)
