import OMAStatements.S_mo_371240
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_371240.main := by
  intro P hP
  classical
  have htot : ∀ Q : Finset ℕ, (∀ p ∈ Q, p.Prime) →
      (∏ p ∈ Q, p).totient = ∏ p ∈ Q, (p - 1) := by
    intro Q hQ
    induction Q using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hpa := hQ a (Finset.mem_insert_self a s)
      have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
        apply Nat.Coprime.prod_right
        intro i hi
        have hpi := hQ i (Finset.mem_insert_of_mem hi)
        exact (Nat.coprime_primes hpa hpi).mpr (fun h => ha (h ▸ hi))
      rw [Nat.totient_mul hcop, Nat.totient_prime hpa,
        ih (fun p hp => hQ p (Finset.mem_insert_of_mem hp))]
  refine ⟨?_, ⟨∏ p ∈ P, p, rfl⟩⟩
  rw [htot P (fun p hp => (hP p hp).1)]
  push_cast
  rw [Finset.prod_congr rfl (fun p hp => Nat.cast_sub (hP p hp).1.one_le)]
  apply Finset.prod_induction _ (fun n : ℤ => ∃ x y : ℤ, n = x ^ 2 + y ^ 2)
  · rintro a b ⟨x, y, rfl⟩ ⟨u, v, rfl⟩
    exact ⟨x * u - y * v, x * v + y * u, by ring⟩
  · exact ⟨1, 0, by ring⟩
  · intro p hp
    obtain ⟨-, x, y, hxy⟩ := hP p hp
    exact ⟨x, y, by push_cast; rw [hxy]; ring⟩
