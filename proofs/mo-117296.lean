import OMAStatements.S_mo_117296
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_117296.main := by
  intro p ℓ hp hℓ
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hgeom : ∀ g : ZMod ℓ, (∑ i ∈ Finset.range p, g ^ i) * (g - 1) = g ^ p - 1 :=
    fun g => geom_sum_mul g p
  constructor
  · rintro ⟨n, hn⟩
    have h0 : (∑ i ∈ Finset.range p, ((n : ZMod ℓ)) ^ i) = 0 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mpr hn
      push_cast at this
      exact this
    have hpow : ((n : ZMod ℓ)) ^ p = 1 := by
      have := hgeom (n : ZMod ℓ)
      rw [h0, zero_mul] at this
      exact (sub_eq_zero.mp this.symm)
    by_cases h1 : (n : ZMod ℓ) = 1
    · left
      rw [h1] at h0
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h0
      have : ℓ ∣ p := (ZMod.natCast_eq_zero_iff p ℓ).mp h0
      exact ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp this)
    · right
      have hne : (n : ZMod ℓ) ≠ 0 := by
        intro hz; rw [hz, zero_pow hp.ne_zero] at hpow; exact zero_ne_one hpow
      have hord : orderOf (n : ZMod ℓ) = p := by
        have hd := orderOf_dvd_of_pow_eq_one hpow
        rcases (Nat.dvd_prime hp).mp hd with h | h
        · exact absurd (orderOf_eq_one_iff.mp h) h1
        · exact h
      have hdvd := ZMod.orderOf_dvd_card_sub_one hne
      rw [hord] at hdvd
      exact ((Nat.modEq_iff_dvd' hℓ.one_le).mpr hdvd).symm
  · rintro (rfl | hmod)
    · refine ⟨1, ?_⟩
      simp
    · have hdvd : p ∣ ℓ - 1 := (Nat.modEq_iff_dvd' hℓ.one_le).mp hmod.symm
      have : Fact p.Prime := ⟨hp⟩
      have hcard : p ∣ Fintype.card (ZMod ℓ)ˣ := by rw [ZMod.card_units]; exact hdvd
      obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card p hcard
      refine ⟨((g : ZMod ℓ)).val, ?_⟩
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp
      push_cast
      rw [ZMod.natCast_zmod_val]
      have hgp : (g : ZMod ℓ) ^ p = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← hg, pow_orderOf_eq_one, Units.val_one]
      have hg1 : (g : ZMod ℓ) ≠ 1 := by
        intro h
        have : g = 1 := Units.ext h
        rw [this, orderOf_one] at hg
        exact hp.one_lt.ne hg
      have := hgeom (g : ZMod ℓ)
      rw [hgp, sub_self] at this
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd (sub_eq_zero.mp h) hg1
