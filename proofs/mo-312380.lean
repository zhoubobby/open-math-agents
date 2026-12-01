import OMAStatements.S_mo_312380
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_312380.main := by
  refine ⟨?_, ?_⟩
  · intro n k S hn hS hk hint
    classical
    let T := S.sigma (fun A => A.offDiag)
    have hT : T.card = n * (k * k - k) := by
      rw [Finset.card_sigma]
      rw [Finset.sum_congr rfl (fun A hA => by rw [Finset.offDiag_card, hk A hA])]
      rw [Finset.sum_const, hS, smul_eq_mul]
    have hmaps : ∀ x ∈ T, x.2 ∈ (Finset.univ : Finset (Fin n)).offDiag := by
      intro x hx
      rw [Finset.mem_sigma, Finset.mem_offDiag] at hx
      rw [Finset.mem_offDiag]
      exact ⟨Finset.mem_univ _, Finset.mem_univ _, hx.2.2.2⟩
    have hinj : Set.InjOn (fun x : (Σ _ : Finset (Fin n), Fin n × Fin n) => x.2) (T : Set _) := by
      rintro ⟨A, a, b⟩ hx ⟨A', a', b'⟩ hx' h
      simp only [T, Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_offDiag] at hx hx'
      simp only at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      by_contra hne
      have hAA : A ≠ A' := by
        intro hAA; apply hne; subst hAA; rfl
      have := hint A hx.1 A' hx'.1 hAA
      have h2 : ({a, b} : Finset (Fin n)) ⊆ A ∩ A' := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hx.2.1, hx'.2.1⟩
        · exact Finset.mem_inter.mpr ⟨hx.2.2.1, hx'.2.2.1⟩
      have := Finset.card_le_card h2
      rw [Finset.card_pair hx.2.2.2] at this
      omega
    have hle := Finset.card_le_card_of_injOn _ hmaps hinj
    rw [hT, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin] at hle
    have h1 : k * (k - 1) = k * k - k := by
      rcases k with _ | k
      · simp
      · rw [Nat.succ_sub_one, Nat.mul_succ]; omega
    have h2 : n * n - n = n * (n - 1) := by
      rcases n with _ | n
      · simp
      · rw [Nat.succ_sub_one, Nat.mul_succ]; omega
    rw [h1]
    rw [h2] at hle
    exact Nat.le_of_mul_le_mul_left hle hn
  · refine ⟨{{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}},
      by decide +kernel, by decide +kernel, by decide +kernel⟩
