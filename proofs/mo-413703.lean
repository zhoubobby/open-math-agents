import OMAStatements.S_mo_413703
import Mathlib

open OMA.S_mo_413703

theorem OMA.solution : type_of% @OMA.S_mo_413703.main := by
  -- power sums of even powers are invariant under permutations and sign changes
  have hperm : ∀ (n k : ℕ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)),
      ∑ i, ((x ∘ σ) i) ^ (2 * k) = ∑ i, (x i) ^ (2 * k) := by
    intro n k x σ
    exact Equiv.sum_comp σ (fun i => (x i) ^ (2 * k))
  have hsign : ∀ (n k : ℕ) (x : Fin n → ℝ) (i : Fin n),
      ∑ j, (Function.update x i (-x i) j) ^ (2 * k) = ∑ j, (x j) ^ (2 * k) := by
    intro n k x i
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j = i
    · subst h; simp [pow_mul]
    · simp [Function.update_of_ne h]
  have u2 : (Finset.univ : Finset (Fin 2 → Bool)) =
      {![true, true], ![true, false], ![false, true], ![false, false]} := by decide
  have u3 : (Finset.univ : Finset (Fin 3 → Bool)) =
      {![true, true, true], ![true, true, false], ![true, false, true], ![true, false, false],
       ![false, true, true], ![false, true, false], ![false, false, true],
       ![false, false, false]} := by decide
  have Q3 : ∀ x : Fin 3 → ℝ, Q x = 2 * ∑ i, (x i) ^ (2 * 2) - (∑ i, (x i) ^ (2 * 1)) ^ 2 := by
    intro x
    simp only [Q, u2]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    simp [Fin.sum_univ_two, Fin.sum_univ_three]
    ring
  have Q4 : ∀ x : Fin 4 → ℝ, Q x =
      -(5 / 3) * (∑ i, (x i) ^ (2 * 1)) ^ 4 +
        12 * (∑ i, (x i) ^ (2 * 1)) ^ 2 * (∑ i, (x i) ^ (2 * 2)) -
        4 * (∑ i, (x i) ^ (2 * 2)) ^ 2 -
        (64 / 3) * (∑ i, (x i) ^ (2 * 1)) * (∑ i, (x i) ^ (2 * 3)) +
        16 * ∑ i, (x i) ^ (2 * 4) := by
    intro x
    simp only [Q, u3]
    repeat rw [Finset.prod_insert (by decide)]
    rw [Finset.prod_singleton]
    simp [Fin.sum_univ_three, Fin.sum_univ_four]
    ring
  refine ⟨fun x => ⟨fun σ => ?_, fun i => ?_⟩, fun x => ⟨fun σ => ?_, fun i => ?_⟩⟩
  · rw [Q3, Q3, hperm, hperm]
  · rw [Q3, Q3, hsign, hsign]
  · rw [Q4, Q4, hperm, hperm, hperm, hperm]
  · rw [Q4, Q4, hsign, hsign, hsign, hsign]
