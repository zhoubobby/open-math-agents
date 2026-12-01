import OMAStatements.S_mo_292734
import Mathlib

open scoped IsMulCommutative in
theorem OMA.solution : type_of% @OMA.S_mo_292734.main := by
  intro p G _ _ hp hG H _ hHc
  have : Fact p.Prime := ⟨hp⟩
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite
  obtain ⟨k, hk⟩ : ∃ k, H.index = p ^ k := by
    have hdvd : H.index ∣ Nat.card G := H.index_dvd_card
    obtain ⟨n, hn⟩ := hG.exists_card_eq
    rw [hn] at hdvd
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    exact ⟨k, hk⟩
  have key : ∀ g : G, ((MonoidHom.transfer (MonoidHom.id H) g : H) : G) = g ^ (p ^ k) := by
    intro g
    rw [MonoidHom.transfer_eq_pow (MonoidHom.id H) g (fun n g₀ hmem => ?_)]
    · simp [hk]
    · have hc := hHc hmem
      rw [Subgroup.mem_center_iff] at hc
      have := hc g₀
      calc g₀⁻¹ * g ^ n * g₀ = (g₀⁻¹ * g ^ n * g₀) * g₀ * g₀⁻¹ := by group
        _ = g₀ * (g₀⁻¹ * g ^ n * g₀) * g₀⁻¹ := by rw [this]
        _ = g ^ n := by group
  refine ⟨k, hk, key, ?_, ?_⟩
  · ext x
    simp only [Set.mem_range, key]
  · intro hexp
    ext g
    rw [key]
    simp only [MonoidHom.one_apply, OneMemClass.coe_one]
    exact (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp) g
