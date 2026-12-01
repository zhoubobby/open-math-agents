import OMAStatements.S_mo_95575
import Mathlib

open OMA.S_mo_95575 in
theorem OMA.solution : type_of% @OMA.S_mo_95575.main := by
  intro S _
  constructor
  · intro hrb X Y Z _ hY _
    obtain ⟨y0, hy0⟩ := hY
    ext w
    simp only [setMul, Set.mem_image2]
    constructor
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩
      exact ⟨x, hx, z, hz, (hrb x y z).symm⟩
    · rintro ⟨x, hx, z, hz, rfl⟩
      exact ⟨x * y0, ⟨x, hx, y0, hy0, rfl⟩, z, hz, hrb x y0 z⟩
  · rintro ⟨s⟩
    refine ⟨Set.univ, ∅, Set.univ, ?_⟩
    intro h
    have hmem : s * s ∈ setMul Set.univ Set.univ := ⟨s, trivial, s, trivial, rfl⟩
    rw [← h] at hmem
    obtain ⟨_, ⟨_, _, _, hy, _⟩, _, _, _⟩ := hmem
    exact hy
