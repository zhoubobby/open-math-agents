import OMAStatements.S_mo_185646
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_185646.main := by
  intro K _ d n f s t
  constructor
  · rintro ⟨hne, heq⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have hi' : s i - t i ≠ 0 := sub_ne_zero.mpr hi
    refine ⟨fun j => if j = i then (s i - t i)⁻¹ else 0, heq, ?_⟩
    rw [Finset.sum_eq_single i]
    · simp [hi']
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  · rintro ⟨u, heq, hsum⟩
    refine ⟨?_, heq⟩
    rintro rfl
    simp at hsum
