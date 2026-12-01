import OMAStatements.S_arxiv_2610_11760
import Mathlib

open OMA.S_arxiv_2610_11760 Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_11760.main := by
  intro m hm A B MA MB δ hMA hMB hA hB hδ
  classical
  -- term for a subset
  let F : Finset (Fin m) → ℝ := fun t => (∏ i ∈ t, δ * B i) * ∏ i ∈ univ \ t, A i
  have hF : ∀ t : Finset (Fin m), F t = δ ^ t.card * (∏ j ∈ t, B j) * ∏ ℓ ∈ tᶜ, A ℓ := by
    intro t
    simp only [F, prod_mul_distrib, prod_const, compl_eq_univ_sdiff]
    try ring
  have hexp : ∏ ℓ, (A ℓ + δ * B ℓ) = ∑ j ∈ range (m + 1), ∑ t ∈ powersetCard j univ, F t := by
    have := prod_add (fun i => δ * B i) A univ
    simp_rw [add_comm (A _)] 
    rw [this, sum_powerset]
    simp [F]
  have hrange : ∀ g : ℕ → ℝ, ∑ j ∈ range (m + 1), g j = g 0 + g 1 + ∑ k ∈ Icc 2 m, g k := by
    intro g
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [show n + 2 + 1 = n + 1 + 1 + 1 by ring, sum_range_succ', sum_range_succ']
    have : ∑ k ∈ Icc 2 (n + 2), g k = ∑ k ∈ range (n + 1), g (k + 1 + 1) := by
      rw [show Icc 2 (n + 2) = Ico 2 (n + 1 + 2) by ext; simp; omega]
      rw [sum_Ico_eq_sum_range]
      refine sum_congr (by congr 1) fun k _ => by congr 1; ring
    rw [this]
    ring
  refine ⟨?_, ?_⟩
  · rw [hexp, hrange]
    have h0 : ∑ t ∈ powersetCard 0 (univ : Finset (Fin m)), F t = ∏ ℓ, A ℓ := by
      simp [F]
    have h1 : ∑ t ∈ powersetCard 1 (univ : Finset (Fin m)), F t =
        δ * ∑ r, B r * ∏ ℓ ∈ univ.erase r, A ℓ := by
      rw [powersetCard_one, sum_map, mul_sum]
      refine sum_congr rfl fun r _ => ?_
      simp [F, sdiff_singleton_eq_erase]
      ring
    have h2 : ∑ k ∈ Icc 2 m, ∑ t ∈ powersetCard k (univ : Finset (Fin m)), F t =
        remainder m A B δ := by
      simp only [remainder, mul_sum]
      refine sum_congr rfl fun k hk => sum_congr rfl fun t ht => ?_
      rw [mem_powersetCard] at ht
      rw [mem_Icc] at hk
      rw [hF, ht.2]
      have : δ ^ k = δ ^ 2 * δ ^ (k - 2) := by rw [← pow_add]; congr 1; omega
      rw [this]; ring
    rw [h0, h1, h2]
  · simp only [remainder]
    rw [abs_mul, abs_of_nonneg (sq_nonneg δ)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg δ)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    rw [mem_Icc] at hk
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ t ∈ powersetCard k (univ : Finset (Fin m)),
        |δ ^ (k - 2) * (∏ j ∈ t, B j) * ∏ ℓ ∈ tᶜ, A ℓ| ≤ MB ^ k * MA ^ (m - k) := by
      intro t ht
      rw [mem_powersetCard] at ht
      rw [abs_mul, abs_mul, abs_pow, abs_prod, abs_prod]
      have e1 : |δ| ^ (k - 2) ≤ 1 := pow_le_one₀ (abs_nonneg _) hδ
      have e2 : ∏ j ∈ t, |B j| ≤ MB ^ k := by
        rw [← ht.2]
        calc ∏ j ∈ t, |B j| ≤ ∏ _j ∈ t, MB :=
              prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => hB j)
          _ = MB ^ t.card := prod_const _
      have e3 : ∏ ℓ ∈ tᶜ, |A ℓ| ≤ MA ^ (m - k) := by
        have hc : tᶜ.card = m - k := by rw [card_compl, Fintype.card_fin, ht.2]
        rw [← hc]
        calc ∏ ℓ ∈ tᶜ, |A ℓ| ≤ ∏ _ℓ ∈ tᶜ, MA :=
              prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => hA j)
          _ = MA ^ tᶜ.card := prod_const _
      have p1 : 0 ≤ ∏ j ∈ t, |B j| := prod_nonneg fun j _ => abs_nonneg _
      have p2 : 0 ≤ ∏ ℓ ∈ tᶜ, |A ℓ| := prod_nonneg fun j _ => abs_nonneg _
      calc |δ| ^ (k - 2) * (∏ j ∈ t, |B j|) * ∏ ℓ ∈ tᶜ, |A ℓ|
          ≤ 1 * MB ^ k * MA ^ (m - k) := by
            apply mul_le_mul (mul_le_mul e1 e2 p1 zero_le_one) e3 p2 (by positivity)
        _ = MB ^ k * MA ^ (m - k) := by ring
    calc ∑ t ∈ powersetCard k (univ : Finset (Fin m)),
          |δ ^ (k - 2) * (∏ j ∈ t, B j) * ∏ ℓ ∈ tᶜ, A ℓ|
        ≤ ∑ _t ∈ powersetCard k (univ : Finset (Fin m)), MB ^ k * MA ^ (m - k) :=
          sum_le_sum hterm
      _ = (m.choose k : ℝ) * MB ^ k * MA ^ (m - k) := by
          rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
