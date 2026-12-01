import OMAStatements.S_mo_324454
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_324454.main := by
  intro X op one hLD hl hr
  refine ⟨?_, ?_⟩
  · intro x p hp0 hps n
    induction n with
    | zero => rw [hps 0, hp0]
    | succ n ih =>
      calc p (n + 1 + 1) = op x (p (n + 1)) := hps _
        _ = op x (op (p n) (p n)) := by rw [ih]
        _ = op (op x (p n)) (op x (p n)) := hLD _ _ _
        _ = op (p (n + 1)) (p (n + 1)) := by rw [← hps n]
  · intro hperm ⟨a, b, hab⟩ hassoc
    have hall : ∀ x : X, x = one := by
      intro x
      let q : ℕ → X := fun k => Nat.rec x (fun _ acc => op x acc) k
      have hq0 : q 0 = x := rfl
      have hqs : ∀ k, q (k + 1) = op x (q k) := fun k => rfl
      have hmul : ∀ i j, op (q i) (q j) = q (i + j + 1) := by
        intro i j
        induction i with
        | zero => rw [hq0, zero_add, hqs]
        | succ i ih =>
          rw [hqs i, hassoc, ih, show i + 1 + j + 1 = (i + j + 1) + 1 by omega, hqs]
      obtain ⟨n, hn⟩ := hperm x x (fun n => q (Nat.fib (n + 1) - 1)) (by show q (Nat.fib (0 + 1) - 1) = x; rw [show Nat.fib (0 + 1) - 1 = 0 by simp, hq0])
        (by show q (Nat.fib (1 + 1) - 1) = x; rw [show Nat.fib (1 + 1) - 1 = 0 by simp, hq0]) (by
          intro n
          show q (Nat.fib (n + 2 + 1) - 1) = op (q (Nat.fib (n + 1 + 1) - 1)) (q (Nat.fib (n + 1) - 1))
          have h1 : 0 < Nat.fib (n + 1) := Nat.fib_pos.mpr (by omega)
          have h2 : 0 < Nat.fib (n + 1 + 1) := Nat.fib_pos.mpr (by omega)
          have h3 : Nat.fib (n + 2 + 1) = Nat.fib (n + 1 + 1) + Nat.fib (n + 1) := by
            rw [show n + 2 + 1 = (n + 1) + 2 by ring, Nat.fib_add_two]; ring
          have E : Nat.fib (n + 2 + 1) - 1 = Nat.fib (n + 1 + 1) - 1 + (Nat.fib (n + 1) - 1) + 1 := by
            omega
          rw [hmul, E])
      set k := Nat.fib (n + 1) - 1
      have hup : ∀ j, q (k + j) = one := by
        intro j
        induction j with
        | zero => exact hn
        | succ j ih => rw [show k + (j + 1) = (k + j) + 1 from rfl, hqs, ih, hr]
      have h23 : q 2 = q 3 := by
        have := hLD x x x
        rw [show op x x = q 1 from rfl, show op x (q 1) = q 2 from rfl] at this
        rw [this]
        exact hmul 1 1
      have hconst : ∀ j, q (2 + j) = q 2 := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [← add_assoc, hqs, ih]
          exact h23.symm
      have hq2 : q 2 = one := by
        have e1 := hup (2 + 0 + k)
        rw [show k + (2 + 0 + k) = 2 + (2 * k) by omega, hconst] at e1
        exact e1
      calc x = op one x := (hl x).symm
        _ = op (q 2) (q 0) := by rw [hq2, hq0]
        _ = q 3 := hmul 2 0
        _ = q 2 := h23.symm
        _ = one := hq2
    exact hab ((hall a).trans (hall b).symm)
