import OMAStatements.S_mo_134653
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_134653.main := by
  intro R _ x u h0 h1 hrec k hk
  have Q : ∀ j n, u (j + n + 2) = u (j + 1) * u (n + 1) - u j * u n ∧
      u (j + (n + 1) + 2) = u (j + 1) * u (n + 1 + 1) - u j * u (n + 1) := by
    intro j n
    induction n with
    | zero =>
      have e2 : u 2 = x * x - 1 := by rw [hrec 0, h1, h0]; try ring
      refine ⟨?_, ?_⟩
      · rw [show j + 0 + 2 = j + 2 by omega, hrec j, h1, h0]; try ring
      · rw [show j + (0 + 1) + 2 = (j + 1) + 2 by omega, show 0 + 1 + 1 = 2 by rfl, e2,
          hrec (j + 1), hrec j, h1]; try ring
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have a1 : u (j + n + 2) = u (j + 1) * u (n + 1) - u j * u n := ih.1
      have a2 : u (j + n + 2 + 1) = u (j + 1) * u (n + 1 + 1) - u j * u (n + 1) := by
        rw [show j + n + 2 + 1 = j + (n + 1) + 2 by omega]; exact ih.2
      have e1 : u (j + (n + 1 + 1) + 2) = x * u (j + n + 2 + 1) - u (j + n + 2) := by
        rw [show j + (n + 1 + 1) + 2 = (j + n + 2) + 2 by omega]; exact hrec _
      rw [e1, a1, a2, hrec (n + 1), hrec n]
      ring
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [show 2 * (j + 1) = j + j + 2 by ring, (Q j j).1, show j + 1 - 1 = j by omega]
  ring
