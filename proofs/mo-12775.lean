import OMAStatements.S_mo_12775
import Mathlib

open OMA.S_mo_12775

theorem OMA.solution : type_of% @OMA.S_mo_12775.main := by
  intro V _ H hH
  have c2 : ∀ x y : V, (insert x ({y} : Finset V)).card ≤ 2 := by
    intro x y
    calc (insert x ({y} : Finset V)).card ≤ ({y} : Finset V).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  have d3 : ∀ a b c : V, ({a, b, c} : Finset V) ∈ H → a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    intro a b c h
    have hc := hH _ h
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      rw [Finset.insert_idem] at hc
      have := c2 a c; omega
    · rintro rfl
      rw [Finset.insert_eq_of_mem (by simp : a ∈ insert b ({a} : Finset V))] at hc
      have := c2 b a; omega
    · rintro rfl
      rw [Finset.insert_eq_of_mem (by simp : b ∈ ({b} : Finset V)) ] at hc
      have := c2 a b; omega
  have perm : ∀ x y z : V, ∀ x' y' z' : V, ({x, y, z} : Finset V) = {x', y', z'} →
      ({x, y, z} : Finset V) ∈ H → ({x', y', z'} : Finset V) ∈ H := by
    intro x y z x' y' z' e h; rw [← e]; exact h
  constructor
  · rintro ⟨i, j, k, ⟨l, h1, h2, h3⟩, h4⟩
    obtain ⟨a1, a2, a3⟩ := d3 _ _ _ h1
    obtain ⟨b1, b2, b3⟩ := d3 _ _ _ h2
    obtain ⟨c1, c2', c3⟩ := d3 _ _ _ h4
    refine ⟨i, j, k, l, c1, c2', a2, c3, a3, b3.symm, h4, h1, ?_, ?_⟩
    · apply perm l k i
      · ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · exact h3
    · apply perm j l k
      · ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · exact h2
  · rintro ⟨a, b, c, d, -, -, -, -, -, -, h1, h2, h3, h4⟩
    refine ⟨a, b, c, ⟨d, h2, ?_, ?_⟩, h1⟩
    · apply perm b c d
      · ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · exact h4
    · apply perm a c d
      · ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · exact h3
