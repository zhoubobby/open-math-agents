import OMAStatements.S_mo_374341
import Mathlib

open OMA.S_mo_374341 in
theorem OMA.solution : type_of% @OMA.S_mo_374341.main := by
  intro K
  classical
  have hex : ∀ x y : Fin K → ℕ, x ≠ y → ∃ i, IsGreatest {j | x j ≠ y j} i := by
    intro x y hxy
    obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hxy
    let S := Finset.univ.filter (fun j => x j ≠ y j)
    have hS : S.Nonempty := ⟨j0, by simp [S, hj0]⟩
    refine ⟨S.max' hS, ?_, ?_⟩
    · have := S.max'_mem hS
      simpa [S] using this
    · intro j hj
      exact S.le_max' j (by simpa [S] using hj)
  have hsymm : ∀ x y : Fin K → ℕ, {j | x j ≠ y j} = {j | y j ≠ x j} := by
    intro x y; ext j; simp [ne_comm]
  have hgt : ∀ (x y : Fin K → ℕ) (i : Fin K), IsGreatest {j | x j ≠ y j} i →
      ∀ j, i < j → x j = y j := by
    intro x y i hi j hj
    by_contra hne
    exact absurd (hi.2 hne) (not_le.mpr hj)
  refine ⟨fun x => Or.inl rfl, ?_, ?_, ?_⟩
  · rintro x y (rfl | ⟨hxy, i, hi, hlt⟩) (h2 | ⟨hyx, i', hi', hlt'⟩)
    · rfl
    · rfl
    · exact h2.symm
    · rw [hsymm] at hi
      have := hi.unique hi'
      subst this
      omega
  · rintro x y z (rfl | ⟨hxy, i, hi, hlt⟩) (rfl | ⟨hyz, k, hk, hlt'⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hyz, k, hk, hlt'⟩
    · exact Or.inr ⟨hxy, i, hi, hlt⟩
    · right
      rcases lt_trichotomy i k with h | h | h
      · -- greatest difference at k
        have hxk : x k = y k := hgt x y i hi k h
        have hne : x ≠ z := by
          intro hxz; rw [hxz] at hxk; omega
        refine ⟨hne, k, ⟨?_, ?_⟩, by omega⟩
        · show x k ≠ z k; omega
        · intro j hj
          by_contra hjk
          push Not at hjk
          have e1 := hgt x y i hi j (lt_trans h hjk)
          have e2 := hgt y z k hk j hjk
          exact hj (e1.trans e2)
      · subst h
        have hne : x ≠ z := by
          intro hxz; rw [hxz] at hlt; omega
        refine ⟨hne, i, ⟨?_, ?_⟩, by omega⟩
        · show x i ≠ z i; omega
        · intro j hj
          by_contra hjk
          push Not at hjk
          exact hj ((hgt x y i hi j hjk).trans (hgt y z i hk j hjk))
      · have hyz' : y i = z i := hgt y z k hk i h
        have hne : x ≠ z := by
          intro hxz; rw [hxz] at hlt; omega
        refine ⟨hne, i, ⟨?_, ?_⟩, by omega⟩
        · show x i ≠ z i; omega
        · intro j hj
          by_contra hjk
          push Not at hjk
          exact hj ((hgt x y i hi j hjk).trans (hgt y z k hk j (lt_trans h hjk)))
  · intro x y
    by_cases hxy : x = y
    · exact Or.inl (Or.inl hxy)
    · obtain ⟨i, hi⟩ := hex x y hxy
      have hne : x i ≠ y i := hi.1
      rcases lt_or_gt_of_ne hne with h | h
      · right; right
        exact ⟨Ne.symm hxy, i, by rw [← hsymm]; exact hi, h⟩
      · left; right
        exact ⟨hxy, i, hi, h⟩
