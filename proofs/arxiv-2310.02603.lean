import OMAStatements.S_arxiv_2310_02603
import Mathlib

open Filter Topology OMA.S_arxiv_2310_02603 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2310_02603.main := by
  intro m hm δ hδ
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  have hδm : -1 < δ / m := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  set c := 2 + δ / m with hc
  have hcpos : 0 < c := by linarith
  set e := (m : ℝ) + 2 + δ + δ / m with he
  have hepos : 0 < e := by linarith
  have hce : c + m + δ = e := by rw [hc, he]; ring
  have hpos1 : ∀ k : ℕ, m ≤ k → 0 < (k : ℝ) + δ := by
    intro k hk; have : (m : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hpos2 : ∀ k : ℕ, m ≤ k → 0 < (k : ℝ) + 3 + δ + δ / m := by
    intro k hk; have : (m : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hG0 : 0 < Real.Gamma (m + δ) := Real.Gamma_pos_of_pos (hpos1 m le_rfl)
  have hGe : 0 < Real.Gamma e := Real.Gamma_pos_of_pos hepos
  have hpdef : ∀ k : ℕ, p m δ k = c * (Real.Gamma (k + δ) * Real.Gamma e) /
      (Real.Gamma (m + δ) * Real.Gamma (k + 3 + δ + δ / m)) := by
    intro k; unfold p; rw [hc, he]
  have hppos : ∀ k : ℕ, m ≤ k → 0 < p m δ k := by
    intro k hk
    rw [hpdef]
    have := Real.Gamma_pos_of_pos (hpos1 k hk)
    have := Real.Gamma_pos_of_pos (hpos2 k hk)
    positivity
  -- part 1
  have P1 : p m δ m = c / e := by
    rw [hpdef, show (m : ℝ) + 3 + δ + δ / m = e + 1 by rw [he]; ring, Real.Gamma_add_one hepos.ne']
    have := hG0.ne'
    have := hGe.ne'
    have := hepos.ne'
    field_simp
  -- part 2 in the form of a recurrence
  have P2 : ∀ j : ℕ, m ≤ j →
      p m δ (j + 1) = ((j : ℝ) + δ) / c * p m δ j - ((j + 1 : ℕ) + δ) / c * p m δ (j + 1) := by
    intro j hj
    have h1 := hpos1 j hj
    have h2 := hpos2 j hj
    have g1 : Real.Gamma (((j + 1 : ℕ) : ℝ) + δ) = ((j : ℝ) + δ) * Real.Gamma ((j : ℝ) + δ) := by
      rw [show ((j + 1 : ℕ) : ℝ) + δ = ((j : ℝ) + δ) + 1 by push_cast; ring,
        Real.Gamma_add_one h1.ne']
    have g2 : Real.Gamma (((j + 1 : ℕ) : ℝ) + 3 + δ + δ / m) =
        ((j : ℝ) + 3 + δ + δ / m) * Real.Gamma ((j : ℝ) + 3 + δ + δ / m) := by
      rw [show ((j + 1 : ℕ) : ℝ) + 3 + δ + δ / m = ((j : ℝ) + 3 + δ + δ / m) + 1 by push_cast; ring,
        Real.Gamma_add_one h2.ne']
    have hA := Real.Gamma_pos_of_pos h1
    have hB := Real.Gamma_pos_of_pos h2
    have key : (c + ((j + 1 : ℕ) : ℝ) + δ) * p m δ (j + 1) = ((j : ℝ) + δ) * p m δ j := by
      have ec : c + ((j + 1 : ℕ) : ℝ) + δ = (j : ℝ) + 3 + δ + δ / m := by
        rw [hc]; push_cast; ring
      rw [ec, hpdef (j + 1), hpdef j, g1, g2]
      have alg : ∀ (X Y c G H g0 ge : ℝ), X ≠ 0 → H ≠ 0 → g0 ≠ 0 →
          X * (c * (Y * G * ge) / (g0 * (X * H))) = Y * (c * (G * ge) / (g0 * H)) := by
        intro X Y c G H g0 ge hX hH hg
        field_simp
      exact alg _ _ _ _ _ _ _ h2.ne' hB.ne' hG0.ne'
    have := hcpos.ne'
    field_simp
    first
      | linear_combination key
      | linear_combination -key
      | (push_cast at key ⊢; linear_combination key)
      | (push_cast at key ⊢; linear_combination -key)
  refine ⟨by rw [P1, he]; ring_nf, ?_, ?_⟩
  · intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [show j + 1 - 1 = j by omega]
    have h := P2 j (by omega)
    calc p m δ (j + 1) = _ := h
      _ = _ := by push_cast; ring
  · -- part 3
    let a : ℕ → ℝ := fun j => p m δ (m + j)
    let Q : ℕ → ℝ := fun j => (((m + j : ℕ) : ℝ) + δ) * a j
    have ha : ∀ j, 0 < a j := fun j => hppos (m + j) (by omega)
    have hQ : ∀ j, 0 ≤ Q j := fun j => (mul_pos (hpos1 (m + j) (by omega)) (ha j)).le
    have hstep : ∀ j, c * a (j + 1) = Q j - Q (j + 1) := by
      intro j
      have := P2 (m + j) (by omega)
      simp only [a, Q]
      rw [show m + (j + 1) = m + j + 1 by omega]
      field_simp at this
      linarith
    have hanti : Antitone Q := by
      apply antitone_nat_of_succ_le
      intro j
      have := hstep j
      have := ha (j + 1)
      nlinarith
    have hpart : ∀ N, ∑ i ∈ Finset.range (N + 1), a i = a 0 + (Q 0 - Q N) / c := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, show a (N + 1) = (Q N - Q (N + 1)) / c by
          rw [← hstep N]; field_simp]
        ring
    set L := ⨅ j, Q j with hL
    have hbdd : BddBelow (Set.range Q) := ⟨0, by rintro _ ⟨j, rfl⟩; exact hQ j⟩
    have hlim : Tendsto Q atTop (𝓝 L) := tendsto_atTop_ciInf hanti hbdd
    have hL0 : 0 ≤ L := le_ciInf hQ
    have hsum : Summable a := by
      apply summable_of_sum_range_le (c := a 0 + Q 0 / c) (fun j => (ha j).le)
      intro n
      rcases n with _ | N
      · simp only [Finset.range_zero, Finset.sum_empty]
        exact add_nonneg (ha 0).le (div_nonneg (hQ 0) hcpos.le)
      · rw [hpart N]
        have := hQ N
        have : (Q 0 - Q N) / c ≤ Q 0 / c := by
          apply div_le_div_of_nonneg_right (by linarith) hcpos.le
        linarith
    have hLz : L = 0 := by
      by_contra hne
      have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hne)
      have hcmp : ∀ j : ℕ, L * (1 / |(j : ℝ) + ((m : ℝ) + δ)| ^ (1 : ℝ)) ≤ a j := by
        intro j
        have hq : L ≤ Q j := ciInf_le hbdd j
        have hp := hpos1 (m + j) (by omega)
        have e1 : (j : ℝ) + ((m : ℝ) + δ) = ((m + j : ℕ) : ℝ) + δ := by push_cast; ring
        rw [e1, abs_of_pos hp, Real.rpow_one]
        rw [show L * (1 / (((m + j : ℕ) : ℝ) + δ)) = L / (((m + j : ℕ) : ℝ) + δ) by ring,
          div_le_iff₀ hp]
        simp only [Q] at hq
        linarith
      have hs2 : Summable (fun j : ℕ => L * (1 / |(j : ℝ) + ((m : ℝ) + δ)| ^ (1 : ℝ))) :=
        Summable.of_nonneg_of_le (fun j => by positivity) hcmp hsum
      have hs3 := (summable_mul_left_iff hLpos.ne').mp hs2
      have := (Real.summable_one_div_nat_add_rpow ((m : ℝ) + δ) 1).mp hs3
      exact lt_irrefl _ this
    rw [hLz] at hlim
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => (ha j).le)]
    rw [← tendsto_add_atTop_iff_nat 1]
    simp_rw [hpart]
    have hval : a 0 + (Q 0 - 0) / c = 1 := by
      simp only [Q, a, Nat.add_zero, P1]
      rw [sub_zero]
      field_simp
      linear_combination hce
    rw [← hval]
    exact tendsto_const_nhds.add ((tendsto_const_nhds.sub hlim).div_const c)
