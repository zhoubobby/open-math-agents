import OMAStatements.S_arxiv_2510_08947
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_08947.main := by
  intro d α q τ hd hα hq hqd h0 hrec
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have hqd' : q * ((d : ℝ) - 2) < (d : ℝ) - α := (lt_div_iff₀ hd2).mp hqd
  have hstep : ∀ j, τ (j + 2) - τ (j + 1) = q * (τ (j + 1) - τ j) := by
    intro j; rw [hrec (j + 1), hrec j]; ring
  have hδ0 : 0 < τ 1 - τ 0 := by
    rw [hrec 0, h0]; nlinarith
  have hδ : ∀ j, 0 < τ (j + 1) - τ j := by
    intro j
    induction j with
    | zero => exact hδ0
    | succ j ih => rw [hstep j]; exact mul_pos hq ih
  have hmono : StrictMono τ := strictMono_nat_of_lt_succ (fun j => by linarith [hδ j])
  refine ⟨hmono, ?_⟩
  intro t ht hL
  have hex : ∃ j, t ≤ τ j := by
    by_cases hq1 : 1 ≤ q
    · have hδge : ∀ j, τ 1 - τ 0 ≤ τ (j + 1) - τ j := by
        intro j
        induction j with
        | zero => exact le_refl _
        | succ j ih =>
          rw [hstep j]
          nlinarith [hδ j]
      have hlin : ∀ j : ℕ, τ 0 + j * (τ 1 - τ 0) ≤ τ j := by
        intro j
        induction j with
        | zero => simp
        | succ j ih => push_cast; linarith [hδge j]
      obtain ⟨N, hN⟩ := exists_nat_gt ((t - τ 0) / (τ 1 - τ 0))
      refine ⟨N, ?_⟩
      have := (div_lt_iff₀ hδ0).mp hN
      linarith [hlin N]
    · push Not at hq1
      have hLt := hL hq1
      set L := (2 - α) / (1 - q) with hLdef
      have h1q : 0 < 1 - q := by linarith
      have hLfix : q * L + 2 - α = L := by
        rw [hLdef]; field_simp; ring
      have hclosed : ∀ j : ℕ, τ j = L + (τ 0 - L) * q ^ j := by
        intro j
        induction j with
        | zero => simp
        | succ j ih => rw [hrec j, ih, pow_succ]; linear_combination hLfix
      have hpos : 0 < (L - t) / (L - τ 0) := by
        apply div_pos <;> linarith
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos hq1
      refine ⟨N, ?_⟩
      rw [hclosed N]
      have hL0 : 0 < L - τ 0 := by linarith
      have := (lt_div_iff₀ hL0).mp hN
      nlinarith
  classical
  let j₀ := Nat.find hex
  have hj₀ : t ≤ τ j₀ := Nat.find_spec hex
  have hj₀ne : j₀ ≠ 0 := by
    intro h
    have : t ≤ τ 0 := by rw [← h]; exact hj₀
    linarith
  refine ⟨j₀, Nat.one_le_iff_ne_zero.mpr hj₀ne, hj₀, ?_⟩
  have := Nat.find_min hex (show j₀ - 1 < j₀ by omega)
  push Not at this
  exact this
