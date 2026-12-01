import OMAStatements.S_mo_33767
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_33767.main := by
  constructor
  · intro G _ _ k hcard
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    obtain ⟨P⟩ : Nonempty (Sylow 3 G) := inferInstance
    have hfac : Nat.factorization (3 ^ k * 2) 3 = k := by
      rw [Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply,
        Nat.Prime.factorization_pow (by norm_num)]
      simp [Nat.factorization_eq_zero_of_not_dvd]
    have hP : Nat.card (P : Subgroup G) = 3 ^ k := by
      rw [P.card_eq_multiplicity, hcard, hfac]
    have hidx : (P : Subgroup G).index = 2 := by
      have h := (P : Subgroup G).card_mul_index
      rw [hP, hcard] at h
      have h3 : 0 < 3 ^ k := by positivity
      nlinarith
    exact ⟨P, Subgroup.normal_of_index_eq_two hidx, hP⟩
  · rintro ⟨N, hN, hcard⟩
    have hG : Nat.card (Equiv.Perm (Fin 4)) = 24 := by simp [Nat.card_perm]; rfl
    have hmul := N.card_mul_index
    rw [hG] at hmul
    rcases hcard with h8 | h3
    · have hidx : N.index = 3 := by rw [h8] at hmul; omega
      have hsw : ∀ σ : Equiv.Perm (Fin 4), σ.IsSwap → σ ∈ N := by
        intro σ hσ
        have := N.pow_index_mem σ
        rw [hidx] at this
        obtain ⟨x, y, hxy, rfl⟩ := hσ
        have h2 : (Equiv.swap x y) ^ 3 = Equiv.swap x y := by
          rw [pow_succ, sq, Equiv.swap_mul_self, one_mul]
        rwa [h2] at this
      have htop : (⊤ : Subgroup (Equiv.Perm (Fin 4))) ≤ N := by
        rw [← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
        exact fun σ hσ => hsw σ hσ
      have : N = ⊤ := top_le_iff.mp htop
      rw [this, Subgroup.card_top, hG] at h8
      norm_num at h8
    · have hidx : N.index = 8 := by rw [h3] at hmul; omega
      have hc : ∀ σ : Equiv.Perm (Fin 4), σ.IsThreeCycle → σ ∈ N := by
        intro σ hσ
        have := N.pow_index_mem σ
        rw [hidx] at this
        have h3o : σ ^ 3 = 1 := by rw [← hσ.orderOf]; exact pow_orderOf_eq_one σ
        have : σ⁻¹ ∈ N := by
          have e : σ ^ 8 = σ⁻¹ := by
            rw [eq_inv_iff_mul_eq_one, ← pow_succ, show 8 + 1 = 3 * 3 by norm_num, pow_mul, h3o,
              one_pow]
          rwa [e] at this
        simpa using N.inv_mem this
      have hA : alternatingGroup (Fin 4) ≤ N := by
        rw [← Equiv.Perm.closure_three_cycles_eq_alternating, Subgroup.closure_le]
        exact fun σ hσ => hc σ hσ
      have hle := Subgroup.card_le_of_le hA
      have hA12 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
        rw [Nat.card_eq_fintype_card]; decide
      omega
