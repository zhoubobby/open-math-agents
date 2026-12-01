import OMAStatements.S_mo_311790
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_311790.main := by
  intro n hn
  have : NeZero n := ⟨by omega⟩
  constructor
  · intro hp k hk v hv
    have : Fact n.Prime := ⟨hp⟩
    have hmul : ∀ m : ℕ, v ((m : ZMod n) * k) = v 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.cast_succ, add_mul, one_mul, hv, ih]
    intro i
    have : i = (((i * k⁻¹).val : ℕ) : ZMod n) * k := by
      rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hk, mul_one]
    rw [this, hmul]
  · intro h
    by_contra hp
    obtain ⟨d, hdn, hd2, hdlt⟩ := Nat.exists_dvd_of_not_prime2 hn hp
    let v : ZMod n → ℝ := fun i => if d ∣ i.val then 1 else 0
    have hk : ((d : ℕ) : ZMod n) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h; exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
    have hdv : ((d : ℕ) : ZMod n).val = d := ZMod.val_natCast_of_lt hdlt
    have hper : ∀ i, v (i + (d : ZMod n)) = v i := by
      intro i
      have hiff : d ∣ (i + (d : ZMod n)).val ↔ d ∣ i.val := by
        rw [ZMod.val_add, hdv, Nat.dvd_mod_iff hdn, Nat.dvd_add_self_right]
      simp only [v, hiff]
    have h1 := h (d : ZMod n) hk v hper 1
    have : Fact (1 < n) := ⟨hn⟩
    simp only [v, ZMod.val_one, ZMod.val_zero, dvd_zero, if_true] at h1
    rw [if_neg (by intro h; exact absurd (Nat.le_of_dvd one_pos h) (by omega))] at h1
    norm_num at h1
