import OMAStatements.S_mo_451789
import Mathlib

open Finset OMA.S_mo_451789 in
theorem OMA.solution : type_of% @OMA.S_mo_451789.main := by
  have part1 : ∀ (R : Type) [Ring R] (x y : R) (m : ℕ),
      (ad x)^[m] y = ∑ i ∈ range (m + 1),
        (-1) ^ i * (m.choose i : R) * x ^ (m - i) * y * x ^ i := by
    intro R _ x y m
    let f : ℕ → ℕ → R := fun i j => (-1) ^ i * x ^ j * y * x ^ i
    have key : ∀ m : ℕ, (ad x)^[m] y = ∑ ij ∈ antidiagonal m, m.choose ij.1 • f ij.1 ij.2 := by
      intro m
      induction m with
      | zero => simp [f]
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, sum_antidiagonal_choose_succ_nsmul f m]
        unfold ad
        rw [mul_sum, sum_mul, sub_eq_add_neg, ← sum_neg_distrib]
        congr 1
        · apply sum_congr rfl
          intro ij _
          have hc : x * (-1 : R) ^ ij.1 = (-1) ^ ij.1 * x :=
            ((Commute.neg_one_left x).pow_left ij.1).eq.symm
          simp only [f, mul_smul_comm, pow_succ', mul_assoc]
          rw [← mul_assoc x, hc, mul_assoc]
        · apply sum_congr rfl
          intro ij hij
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
          rw [Nat.choose_symm_of_eq_add hij.symm]
          simp only [f, smul_mul_assoc, ← smul_neg]
          congr 1
          rw [pow_succ, pow_succ]
          noncomm_ring
    rw [key, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => m.choose i • f i j)]
    apply sum_congr rfl
    intro i _
    simp only [f, nsmul_eq_mul]
    have hc : Commute ((m.choose i : ℕ) : R) ((-1 : R) ^ i) := (Nat.cast_commute _ _)
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hc.eq]
  have part2 : ∀ (R : Type) [Ring R] (p : ℕ) [Fact p.Prime] [CharP R p] (x y : R),
      (ad x)^[p] y = ad (x ^ p) y := by
    intro R _ p hp _ x y
    have hp1 : 1 < p := hp.out.one_lt
    rw [part1, Finset.sum_eq_add_of_mem 0 p (by simp) (by simp) (by omega)]
    · simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, mul_one,
        Nat.choose_self, Nat.sub_self, neg_one_pow_char R p]
      unfold ad
      noncomm_ring
    · intro c hc hne
      rw [mem_range] at hc
      have : (p.choose c : R) = 0 := by
        rw [CharP.cast_eq_zero_iff R p]
        exact hp.out.dvd_choose_self (by omega) (by omega)
      rw [this]; simp
  refine ⟨part1, part2, ?_⟩
  intro R _ p hp _ x y k
  induction k generalizing y with
  | zero => simp [ad]
  | succ k ih =>
    rw [pow_succ, Function.iterate_mul]
    have hfun : (ad x)^[p ^ k] = ad (x ^ p ^ k) := funext ih
    rw [hfun, part2, ← pow_mul]
