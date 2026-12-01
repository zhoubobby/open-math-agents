import OMAStatements.S_mo_70812
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_70812.main := by
  intro f
  let F : ℕ × ℕ × ℕ → ENNReal := fun p =>
    if 2 * p.2.2 ≤ p.1 + p.2.1 then f p.1 p.2.1 p.2.2 (p.1 + p.2.1 - 2 * p.2.2) else 0
  let G : ℕ × ℕ × ℕ → ENNReal := fun q =>
    if q.2.2 ≤ 2 * q.2.1 + q.1 then f q.2.2 (2 * q.2.1 + q.1 - q.2.2) q.2.1 q.1 else 0
  have hL : (∑' n : ℕ, ∑' m : ℕ, ∑ μ ∈ Finset.range ((m + n) / 2 + 1),
      f n m μ (n + m - 2 * μ)) = ∑' p, F p := by
    rw [ENNReal.tsum_prod']
    congr 1; funext n
    rw [ENNReal.tsum_prod']
    congr 1; funext m
    rw [tsum_eq_sum (s := Finset.range ((m + n) / 2 + 1))]
    · apply Finset.sum_congr rfl
      intro μ hμ
      simp only [Finset.mem_range] at hμ
      simp only [F]
      rw [if_pos (by omega)]
    · intro μ hμ
      simp only [Finset.mem_range] at hμ
      simp only [F]
      rw [if_neg (by omega)]
  have hR : (∑' l : ℕ, ∑' μ : ℕ, ∑ n ∈ Finset.range (2 * μ + l + 1),
      f n (2 * μ + l - n) μ l) = ∑' q, G q := by
    rw [ENNReal.tsum_prod']
    congr 1; funext l
    rw [ENNReal.tsum_prod']
    congr 1; funext μ
    rw [tsum_eq_sum (s := Finset.range (2 * μ + l + 1))]
    · apply Finset.sum_congr rfl
      intro n hn
      simp only [Finset.mem_range] at hn
      simp only [G]
      rw [if_pos (by omega)]
    · intro n hn
      simp only [Finset.mem_range] at hn
      simp only [G]
      rw [if_neg (by omega)]
  rw [hL, hR]
  let S : Set (ℕ × ℕ × ℕ) := {p | 2 * p.2.2 ≤ p.1 + p.2.1}
  let T : Set (ℕ × ℕ × ℕ) := {q | q.2.2 ≤ 2 * q.2.1 + q.1}
  have hFS : Function.support F ⊆ S := by
    intro p hp
    by_contra h
    exact hp (by simp only [F]; rw [if_neg (show ¬ (2 * p.2.2 ≤ p.1 + p.2.1) from h)])
  have hGT : Function.support G ⊆ T := by
    intro q hq
    by_contra h
    exact hq (by simp only [G]; rw [if_neg (show ¬ (q.2.2 ≤ 2 * q.2.1 + q.1) from h)])
  let e : S ≃ T :=
    { toFun := fun p => ⟨(p.1.1 + p.1.2.1 - 2 * p.1.2.2, p.1.2.2, p.1.1), by
        have := p.2; simp only [S, T, Set.mem_ofPred_eq] at this ⊢; omega⟩
      invFun := fun q => ⟨(q.1.2.2, 2 * q.1.2.1 + q.1.1 - q.1.2.2, q.1.2.1), by
        have := q.2; simp only [S, T, Set.mem_ofPred_eq] at this ⊢; omega⟩
      left_inv := by
        rintro ⟨⟨n, m, μ⟩, hp⟩
        simp only [S, Set.mem_ofPred_eq] at hp
        apply Subtype.ext
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        show 2 * μ + (n + m - 2 * μ) - n = m
        omega
      right_inv := by
        rintro ⟨⟨l, μ, n⟩, hq⟩
        simp only [T, Set.mem_ofPred_eq] at hq
        apply Subtype.ext
        refine Prod.ext ?_ (Prod.ext rfl rfl)
        show n + (2 * μ + l - n) - 2 * μ = l
        omega }
  rw [← tsum_subtype_eq_of_support_subset hFS, ← tsum_subtype_eq_of_support_subset hGT,
    ← e.tsum_eq]
  apply tsum_congr
  rintro ⟨⟨n, m, μ⟩, hp⟩
  simp only [S, Set.mem_ofPred_eq] at hp
  simp only [F, G, e, Equiv.coe_fn_mk]
  rw [if_pos hp, if_pos (by omega)]
  congr 1
  omega
