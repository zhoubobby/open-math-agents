import OMAStatements.S_mo_317311
import Mathlib

/-- Maximum-modulus argument. If `‖μ‖ ≥ 1` and `k` maximises `‖v k‖`, the row equation at `k` forces the entry of `v`
in block `k.1 + 1`, position `0`, to exist and to be maximal too. Repeating this walks to the right past the last
block, which is impossible. -/
theorem OMA.solution : type_of% @OMA.S_mo_317311.main := by
  intro p N hN μ v hv heq
  by_contra hμ'
  have hμ : 1 ≤ ‖μ‖ := not_lt.mp hμ'
  obtain ⟨k1, hk1⟩ := Function.ne_iff.mp hv
  haveI : Nonempty (Fin p × Fin N) := ⟨k1⟩
  obtain ⟨k0, hk0⟩ := Finite.exists_max (fun k : Fin p × Fin N => ‖v k‖)
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ‖v k0‖ := ⟨_, rfl⟩
  have hmax : ∀ l, ‖v l‖ ≤ m := fun l => by rw [hm]; exact hk0 l
  have hmpos : 0 < m := lt_of_lt_of_le (norm_pos_iff.mpr hk1) (hmax k1)
  have hH0 : ∀ k l : Fin p × Fin N, 0 ≤ OMA.S_mo_317311.Hhat p N k l := by
    intro k l
    unfold OMA.S_mo_317311.Hhat
    have hr : ((k.2 : ℕ) : ℝ) ≤ N := by exact_mod_cast k.2.isLt.le
    apply div_nonneg _ (by positivity)
    apply add_nonneg <;> split_ifs <;> first | positivity | linarith
  have hTeq : ∀ k : Fin p × Fin N, ∑ l, OMA.S_mo_317311.Hhat p N k l * ‖v l‖ =
      ((((k.2 : ℕ) : ℝ) + 1) *
          ∑ l : Fin p × Fin N, (if ((l.1 : ℕ) = (k.1 : ℕ) + 1 ∧ (l.2 : ℕ) = 0) then ‖v l‖ else 0) +
        ((N : ℝ) - ((k.2 : ℕ) : ℝ)) *
          ∑ l : Fin p × Fin N, (if ((l.1 : ℕ) + 1 = (k.1 : ℕ) ∧ (l.2 : ℕ) + 1 = N) then ‖v l‖ else 0)) /
        ((N : ℝ) + 1) := by
    intro k
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro l _
    unfold OMA.S_mo_317311.Hhat
    split_ifs <;> ring
  have one : ∀ (P : Fin p × Fin N → Prop) [DecidablePred P] (g : Fin p × Fin N → ℝ) (c : ℝ), 0 ≤ c →
      (∀ l l', P l → P l' → l = l') → (∀ l, P l → g l ≤ c) → ∑ l, (if P l then g l else 0) ≤ c := by
    intro P _ g c hc huniq hle
    by_cases hex : ∃ l0, P l0
    · obtain ⟨l0, hl0⟩ := hex
      rw [Finset.sum_eq_single l0]
      · rw [if_pos hl0]
        exact hle l0 hl0
      · intro l _ hne
        rw [if_neg (fun hl => hne (huniq l l0 hl hl0))]
      · intro h
        exact absurd (Finset.mem_univ l0) h
    · rw [Finset.sum_eq_zero]
      · exact hc
      · intro l _
        rw [if_neg (fun hl => hex ⟨l, hl⟩)]
  have step : ∀ k : Fin p × Fin N, ‖v k‖ = m →
      ∃ l : Fin p × Fin N, (l.1 : ℕ) = (k.1 : ℕ) + 1 ∧ ‖v l‖ = m := by
    intro k hk
    by_contra hcon
    push_neg at hcon
    have hA : ∃ cA : ℝ, 0 ≤ cA ∧ cA < m ∧
        ∑ l : Fin p × Fin N, (if ((l.1 : ℕ) = (k.1 : ℕ) + 1 ∧ (l.2 : ℕ) = 0) then ‖v l‖ else 0) ≤ cA := by
      by_cases hex : ∃ l0 : Fin p × Fin N, (l0.1 : ℕ) = (k.1 : ℕ) + 1 ∧ (l0.2 : ℕ) = 0
      · obtain ⟨l0, hl0⟩ := hex
        refine ⟨‖v l0‖, norm_nonneg _, lt_of_le_of_ne (hmax l0) (hcon l0 hl0.1), ?_⟩
        apply one _ _ _ (norm_nonneg _)
        · intro l l' hl hl'
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        · intro l hl
          have hll : l = l0 := Prod.ext (Fin.ext (by have := hl0.1; omega)) (Fin.ext (by have := hl0.2; omega))
          rw [hll]
      · refine ⟨0, le_refl _, hmpos, ?_⟩
        apply one _ _ _ (le_refl _)
        · intro l l' hl hl'
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        · intro l hl
          exact absurd ⟨l, hl⟩ hex
    obtain ⟨cA, hcA0, hcAm, hSA⟩ := hA
    have hB : ∑ l : Fin p × Fin N, (if ((l.1 : ℕ) + 1 = (k.1 : ℕ) ∧ (l.2 : ℕ) + 1 = N) then ‖v l‖ else 0) ≤ m := by
      apply one _ _ _ hmpos.le
      · intro l l' hl hl'
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · intro l _
        exact hmax l
    have hr : ((k.2 : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt k.2.isLt
    have hr0 : (0 : ℝ) ≤ ((k.2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hbound : ∑ l, OMA.S_mo_317311.Hhat p N k l * ‖v l‖ < m := by
      rw [hTeq k, div_lt_iff₀ (by positivity)]
      have e1 := mul_le_mul_of_nonneg_left hSA (by linarith : (0 : ℝ) ≤ ((k.2 : ℕ) : ℝ) + 1)
      have e2 := mul_lt_mul_of_pos_left hcAm (by linarith : (0 : ℝ) < ((k.2 : ℕ) : ℝ) + 1)
      have e3 := mul_le_mul_of_nonneg_left hB (by linarith : (0 : ℝ) ≤ (N : ℝ) - ((k.2 : ℕ) : ℝ))
      nlinarith [e1, e2, e3]
    have h1 : ‖μ‖ * m ≤ ∑ l, OMA.S_mo_317311.Hhat p N k l * ‖v l‖ := by
      calc ‖μ‖ * m = ‖μ * v k‖ := by rw [norm_mul, hk]
        _ = ‖∑ l, (OMA.S_mo_317311.Hhat p N k l : ℂ) * v l‖ := by rw [heq k]
        _ ≤ ∑ l, ‖(OMA.S_mo_317311.Hhat p N k l : ℂ) * v l‖ := norm_sum_le _ _
        _ = ∑ l, OMA.S_mo_317311.Hhat p N k l * ‖v l‖ := by
            apply Finset.sum_congr rfl
            intro l _
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hH0 k l)]
    have h2 : m ≤ ‖μ‖ * m := le_mul_of_one_le_left hmpos.le hμ
    linarith
  have iter : ∀ n : ℕ, ∃ l : Fin p × Fin N, (l.1 : ℕ) = (k0.1 : ℕ) + n ∧ ‖v l‖ = m := by
    intro n
    induction n with
    | zero => exact ⟨k0, by simp, hm.symm⟩
    | succ n ih =>
      obtain ⟨l, hl1, hl2⟩ := ih
      obtain ⟨l', hl'1, hl'2⟩ := step l hl2
      exact ⟨l', by omega, hl'2⟩
  obtain ⟨l, hl1, -⟩ := iter p
  have hlt := l.1.isLt
  omega
