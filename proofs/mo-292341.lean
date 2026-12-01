import OMAStatements.S_mo_292341
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_292341.main := by
  intro p _
  refine ⟨fun A _ _ f => ?_, ⟨ℤ, inferInstance, inferInstance, fun f => ?_⟩⟩
  · ext y
    change f (QuotientAddGroup.mk y) = 0
    set N := Nat.card A
    have hN : (N : ℚ_[p]) ≠ 0 := by
      have : 0 < N := Nat.card_pos
      exact_mod_cast this.ne'
    have hy : y = N • (y / N) := by
      rw [nsmul_eq_mul]; field_simp
    rw [hy, QuotientAddGroup.mk_nsmul, map_nsmul, card_nsmul_eq_zero']
  · ext y
    change f (QuotientAddGroup.mk y) = 0
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖y‖
      (show (1 : ℝ) < p by exact_mod_cast (Fact.out : p.Prime).one_lt)
    have hmem : (p : ℚ_[p]) ^ k * y ∈ (PadicInt.subring p).toAddSubgroup := by
      show (p : ℚ_[p]) ^ k * y ∈ PadicInt.subring p
      rw [PadicInt.mem_subring_iff, norm_mul, Padic.norm_p_pow, zpow_neg, zpow_natCast]
      have hpk : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) k
      rw [inv_mul_le_iff₀ hpk, mul_one]
      exact hk.le
    have h0 : (p ^ k : ℕ) • f (QuotientAddGroup.mk y) = 0 := by
      rw [← map_nsmul, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, Nat.cast_pow,
        (QuotientAddGroup.eq_zero_iff _).mpr hmem, map_zero]
    rw [nsmul_eq_mul] at h0
    have hpk : ((p ^ k : ℕ) : ℤ) ≠ 0 := by
      exact_mod_cast (pow_pos (Fact.out : p.Prime).pos k).ne'
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hpk
    · exact h
