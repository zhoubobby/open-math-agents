import OMAStatements.S_arxiv_1910_02271
import Mathlib

open OMA.S_arxiv_1910_02271 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_02271.main := by
  have hR2 : ∀ n ν x, R (n + 2) ν x = 2 * (ν + ((n + 1 : ℕ) : ℂ)) / x * R (n + 1) ν x - R n ν x :=
    fun n ν x => rfl
  -- parity in x
  have par : ∀ n ν x, R n ν (-x) = (-1) ^ n * R n ν x := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro ν x
      match n with
      | 0 => simp [R]
      | 1 => simp [R]; ring
      | k + 2 =>
        rw [hR2 k ν (-x), hR2 k ν x, ih (k + 1) (by omega) ν x, ih k (by omega) ν x]
        rw [div_neg]
        ring
  -- recurrence in the parameter
  have fwd : ∀ n μ x, R (n + 2) μ x = 2 * μ / x * R (n + 1) (μ + 1) x - R n (μ + 2) x := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro μ x
      match n with
      | 0 => simp [R]; ring
      | 1 => simp [R]; push_cast; ring
      | k + 2 =>
        rw [hR2 (k + 2) μ x, ih (k + 1) (by omega) μ x, ih k (by omega) μ x, hR2 (k + 1) (μ + 1) x,
          hR2 k (μ + 2) x]
        push_cast
        ring
  -- reflection in the parameter
  have refl : ∀ n ν x, (-1) ^ n * R n ν x = R n (1 - n - ν) x := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro ν x
      match n with
      | 0 => simp [R]
      | 1 => simp [R]; ring
      | k + 2 =>
        rw [fwd k (1 - ((k + 2 : ℕ) : ℂ) - ν) x]
        have e1 : (1 - ((k + 2 : ℕ) : ℂ) - ν) + 1 = 1 - ((k + 1 : ℕ) : ℂ) - ν := by push_cast; ring
        have e2 : (1 - ((k + 2 : ℕ) : ℂ) - ν) + 2 = 1 - (k : ℂ) - ν := by push_cast; ring
        rw [e1, e2, ← ih (k + 1) (by omega) ν x, ← ih k (by omega) ν x, hR2 k ν x]
        push_cast
        ring
  intro n
  refine ⟨fun ν x _ => ⟨par n ν x, refl n ν x⟩, ?_⟩
  intro α _ z
  unfold Q
  rw [refl n]
  congr 1
  ring
