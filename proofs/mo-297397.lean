import OMAStatements.S_mo_297397
import Mathlib

open ArithmeticFunction OMA.S_mo_297397 in
theorem OMA.solution : type_of% @OMA.S_mo_297397.main := by
  have hM : ∀ x, M (x + 1) = M x + moebius (x + 1) := by
    intro x
    simp only [M]
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le x)]
  have hM1 : M 1 = 1 := by simp [M]
  have hdiv : ∀ N, 1 < N → ∑ d ∈ N.divisors, (moebius d : ℤ) = 0 := by
    intro N hN
    have := congrArg (fun f : ArithmeticFunction ℤ => f N) moebius_mul_coe_zeta
    simp only [coe_mul_zeta_apply] at this
    rw [this, one_apply_ne (by omega)]
  have key : ∀ N, ∑ n ∈ Finset.Ioc 0 N, (if n ∣ N then (moebius (N / n) : ℤ) else 0)
      = ∑ d ∈ N.divisors, (moebius d : ℤ) := by
    intro N
    rw [← Finset.sum_filter]
    have hf : (Finset.Ioc 0 N).filter (· ∣ N) = N.divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h3, by omega⟩
      · rintro ⟨h3, h4⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h3 (by omega), Nat.le_of_dvd (by omega) h3⟩, h3⟩
    rw [hf, Nat.sum_div_divisors N (fun d => (moebius d : ℤ))]
  have hstep : ∀ N n, 0 < n → M ((N + 1) / n) = M (N / n) +
      (if n ∣ N + 1 then (moebius ((N + 1) / n) : ℤ) else 0) := by
    intro N n hn
    rw [Nat.succ_div]
    split_ifs with h
    · rw [hM]
    · simp
  intro N hN
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · simp [M]
    · have ihN := ih hNpos
      rw [Finset.sum_Ioc_succ_top (Nat.zero_le N), Nat.div_self (by omega), hM1]
      have e1 : ∑ n ∈ Finset.Ioc 0 N, M ((N + 1) / n) = ∑ n ∈ Finset.Ioc 0 N, M (N / n) +
          ∑ n ∈ Finset.Ioc 0 N, (if n ∣ N + 1 then (moebius ((N + 1) / n) : ℤ) else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro n hn
        rw [Finset.mem_Ioc] at hn
        exact hstep N n hn.1
      have e2 := key (N + 1)
      rw [Finset.sum_Ioc_succ_top (Nat.zero_le N), if_pos dvd_rfl, Nat.div_self (by omega),
        hdiv (N + 1) (by omega)] at e2
      rw [e1, ihN]
      simp at e2
      linarith
