import OMAStatements.S_arxiv_2212_12451
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_12451.main := by
  intro R _ n M h k hk
  have L1 : ∀ (x y : R), x * y = -(y * x) → ∀ m : ℕ, x * y ^ m = (-1) ^ m * (y ^ m * x) := by
    intro x y hxy m
    induction m with
    | zero => simp
    | succ m ih =>
      calc x * y ^ (m + 1) = (x * y ^ m) * y := by rw [pow_succ, mul_assoc]
        _ = (-1) ^ m * (y ^ m * (x * y)) := by
          rw [ih]
          simp only [mul_assoc]
        _ = (-1) ^ (m + 1) * (y ^ (m + 1) * x) := by
          rw [hxy]
          simp [pow_succ, mul_assoc]
  have anti : ∀ i j, i ≠ j → M i ^ k * M j ^ k = -(M j ^ k * M i ^ k) := by
    intro i j hij
    have h1 : M i * M j ^ k = -(M j ^ k * M i) := by
      rw [L1 _ _ (h i j hij) k, hk.neg_one_pow]
      simp
    have h2 : M j ^ k * M i = -(M i * M j ^ k) := by rw [h1, neg_neg]
    have h3 := L1 _ _ h2 k
    rw [hk.neg_one_pow] at h3
    rw [h3]
    simp
  have key : ∀ (n : ℕ) (a : Fin n → R), (∀ i j, i ≠ j → a i * a j = -(a j * a i)) →
      (∑ i, a i) ^ 2 = ∑ i, a i ^ 2 := by
    intro n
    induction n with
    | zero =>
      intro a _
      simp
    | succ n ih =>
      intro a ha
      have ih' := ih (fun i => a i.castSucc)
        (fun i j hij => ha _ _ (fun e => hij (Fin.castSucc_injective n e)))
      have cross : (∑ i : Fin n, a i.castSucc) * a (Fin.last n) +
          a (Fin.last n) * ∑ i : Fin n, a i.castSucc = 0 := by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero
        intro i _
        rw [ha i.castSucc (Fin.last n) (Fin.castSucc_lt_last i).ne]
        exact neg_add_cancel _
      have e : ∀ S L : R, S * L + L * S = 0 → (S + L) ^ 2 = S ^ 2 + L ^ 2 := by
        intro S L hSL
        have e1 : (S + L) ^ 2 = S ^ 2 + (S * L + L * S) + L ^ 2 := by
          simp only [sq, add_mul, mul_add]
          abel
        rw [e1, hSL, add_zero]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, ← ih']
      exact e _ _ cross
  rw [key n (fun i => M i ^ k) anti]
  apply Finset.sum_congr rfl
  intro i _
  rw [← pow_mul, ← pow_mul, mul_comm]
