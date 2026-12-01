import OMAStatements.S_oeis_a108764
import Mathlib

open OMA.S_oeis_a108764 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a108764.main) := by
  have key : ∀ r p, validNumerator r p → (∀ q < p, ¬ validNumerator r q) →
      encode r = p * partner r p := by
    intro r p h hno
    have hs : sInf {p : ℕ | validNumerator r p} = p := by
      apply le_antisymm (Nat.sInf_le h)
      by_contra hlt
      push Not at hlt
      exact hno _ hlt (Nat.sInf_mem (s := {p : ℕ | validNumerator r p}) ⟨p, h⟩)
    have hp0 : p ≠ 0 := by
      rintro rfl
      exact Nat.not_prime_zero h.1
    unfold encode
    simp only [hs, hp0, if_false]
  have e0 : encode (1, 1) = 4 := by
    have := key (1, 1) 2 (by decide +kernel) (by decide +kernel)
    rw [this]; rfl
  have e1 : encode (2, 1) = 10 := by
    have := key (2, 1) 5 (by decide +kernel) (by decide +kernel)
    rw [this]; rfl
  have e2 : encode (3, 2) = 15 := by
    have := key (3, 2) 5 (by decide +kernel) (by decide +kernel)
    rw [this]; rfl
  have e3 : encode (3, 1) = 33 := by
    have := key (3, 1) 11 (by decide +kernel) (by decide +kernel)
    rw [this]; rfl
  have e4 : encode (4, 3) = 6 := by
    have := key (4, 3) 3 (by decide +kernel) (by decide +kernel)
    rw [this]; rfl
  have e5 : encode (5, 2) = 133 := by
    have := key (5, 2) 19 (by decide +kernel) (by decide +kernel)
    rw [this]; rfl
  have e6 : encode (5, 3) = 209 := by
    have := key (5, 3) 19 (by decide +kernel) (by decide +kernel)
    rw [this]; rfl
  have e7 : encode (4, 1) = 22 := by
    have := key (4, 1) 11 (by decide +kernel) (by decide +kernel)
    rw [this]; rfl
  have e8 : encode (5, 4) = 667 := by
    have := key (5, 4) 29 (by decide +kernel) (by decide +kernel)
    rw [this]; rfl
  have e9 : encode (7, 3) = 65 := by
    have := key (7, 3) 13 (by decide +kernel) (by decide +kernel)
    rw [this]; rfl
  have e10 : encode (8, 5) = 589 := by
    have := key (8, 5) 31 (by decide +kernel) (by decide +kernel)
    rw [this]; rfl
  have e11 : encode (7, 2) = 39 := by
    have := key (7, 2) 13 (by decide +kernel) (by decide +kernel)
    rw [this]; rfl
  have e12 : encode (7, 5) = 1189 := by
    have := key (7, 5) 41 (by decide +kernel) (by decide +kernel)
    rw [this]; rfl
  have e13 : encode (8, 3) = 14 := by
    have := key (8, 3) 7 (by decide +kernel) (by decide +kernel)
    rw [this]; rfl
  have e14 : encode (7, 4) = 91 := by
    have := key (7, 4) 13 (by decide +kernel) (by decide +kernel)
    rw [this]; rfl
  have e15 : encode (5, 1) = 57 := by
    have := key (5, 1) 19 (by decide +kernel) (by decide +kernel)
    rw [this]; rfl
  have hpp : positivePairs = [(1, 1), (2, 1), (3, 2), (3, 1), (4, 3), (5, 2), (5, 3), (4, 1), (5, 4), (7, 3), (8, 5), (7, 2), (7, 5), (8, 3), (7, 4), (5, 1)] := by decide +kernel
  have hl : positivePairs.filter (fun r => decide (encode r ∈ semiprimes)) = positivePairs := by
    apply List.filter_eq_self.mpr
    intro r hr
    rw [hpp] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hr
    simp only [decide_eq_true_eq]
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [e0]; decide +kernel
    · rw [e1]; decide +kernel
    · rw [e2]; decide +kernel
    · rw [e3]; decide +kernel
    · rw [e4]; decide +kernel
    · rw [e5]; decide +kernel
    · rw [e6]; decide +kernel
    · rw [e7]; decide +kernel
    · rw [e8]; decide +kernel
    · rw [e9]; decide +kernel
    · rw [e10]; decide +kernel
    · rw [e11]; decide +kernel
    · rw [e12]; decide +kernel
    · rw [e13]; decide +kernel
    · rw [e14]; decide +kernel
    · rw [e15]; decide +kernel
  intro h
  rw [hl, hpp] at h
  simp at h
