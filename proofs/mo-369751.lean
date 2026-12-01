import OMAStatements.S_mo_369751
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_369751.main := by
  intro n U V hU hV
  have hprime : ∀ p ∈ U ∪ V, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact Nat.prime_of_mem_primeFactors (hU h)
    · exact Nat.prime_of_mem_primeFactors (hV h)
  have hcop : ∀ S T : Finset ℕ, S ⊆ U ∪ V → T ⊆ U ∪ V → Disjoint S T →
      Nat.Coprime (∏ p ∈ S, p) (∏ p ∈ T, p) := by
    intro S T hS hT hST
    apply Nat.Coprime.prod_left
    intro p hp
    apply Nat.Coprime.prod_right
    intro q hq
    have hpq : p ≠ q := by
      intro h; subst h; exact Finset.disjoint_left.mp hST hp hq
    exact (Nat.coprime_primes (hprime p (hS hp)) (hprime q (hT hq))).mpr hpq
  set I := U ∩ V
  set A := U \ V
  set B := V \ U
  have hU' : ∏ p ∈ U, p = (∏ p ∈ I, p) * ∏ p ∈ A, p := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter U V).symm]
    congr 1
    ext x; simp [I, A]; tauto
  have hV' : ∏ p ∈ V, p = (∏ p ∈ I, p) * ∏ p ∈ B, p := by
    rw [← Finset.prod_union]
    · congr 1
      ext x; simp [I, B]; tauto
    · rw [Finset.disjoint_left]; intro x hx hx'; simp [I, B] at hx hx'; tauto
  have hAB : Nat.Coprime (∏ p ∈ A, p) (∏ p ∈ B, p) := by
    apply hcop
    · intro x hx; simp [A] at hx; simp [hx.1]
    · intro x hx; simp [B] at hx; simp [hx.1]
    · rw [Finset.disjoint_left]; intro x hx hx'; simp [A, B] at hx hx'; tauto
  have hgcd : Nat.gcd (∏ p ∈ U, p) (∏ p ∈ V, p) = ∏ p ∈ I, p := by
    rw [hU', hV', Nat.gcd_mul_left, hAB, mul_one]
  have hsymm : ∏ p ∈ symmDiff U V, p = (∏ p ∈ A, p) * ∏ p ∈ B, p := by
    rw [Finset.symmDiff_def, Finset.prod_union]
    rw [Finset.disjoint_left]; intro x hx hx'; simp at hx hx'; tauto
  have hIpos : 0 < ∏ p ∈ I, p := by
    apply Finset.prod_pos
    intro p hp
    exact (hprime p (by simp [I] at hp; simp [hp.1])).pos
  refine ⟨?_, hgcd.symm⟩
  rw [hgcd, hsymm, hU', hV']
  rw [show (∏ p ∈ I, p) * (∏ p ∈ A, p) * ((∏ p ∈ I, p) * ∏ p ∈ B, p) =
      ((∏ p ∈ A, p) * ∏ p ∈ B, p) * (∏ p ∈ I, p) ^ 2 by ring]
  rw [Nat.mul_div_cancel _ (pow_pos hIpos 2)]
