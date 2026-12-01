import OMAStatements.S_arxiv_1910_04459
import Mathlib

open OMA.S_arxiv_1910_04459 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_04459.main := by
  have hmap : ∀ (S : Multiset ℤ) (c n : ℤ), (S.map (fun x => x + c)).count n = S.count (n - c) := by
    intro S c n
    have : n = (n - c) + c := by ring
    rw [this, Multiset.count_map_eq_count' _ _ (add_left_injective c)]
    simp
  have hmap' : ∀ (S : Multiset ℤ) (c n : ℤ), (S.map (fun x => x - c)).count n = S.count (n + c) := by
    intro S c n
    have : n = (n + c) - c := by ring
    rw [this, Multiset.count_map_eq_count' _ _ (sub_left_injective)]
    simp
  have Lup : ∀ A B : Multiset ℤ, up A B - up B A = A - B ∧
      up A B ∩ up B A = (A ∩ B).map (fun x => x + 1) := by
    intro A B
    constructor <;> ext n <;>
      simp only [up, Multiset.count_sub, Multiset.count_add, Multiset.count_inter, hmap] <;>
      omega
  have Ldown : ∀ A B : Multiset ℤ, down A B - down B A = A - B ∧
      down A B ∩ down B A = (A ∩ B).map (fun x => x - 1) := by
    intro A B
    constructor <;> ext n <;>
      simp only [down, Multiset.count_sub, Multiset.count_add, Multiset.count_inter, hmap'] <;>
      omega
  have cancel1 : ∀ S : Multiset ℤ, ((S.map (fun x => x + 1)).map (fun x => x - 1)) = S := by
    intro S; rw [Multiset.map_map]; simp
  have cancel2 : ∀ S : Multiset ℤ, ((S.map (fun x => x - 1)).map (fun x => x + 1)) = S := by
    intro S; rw [Multiset.map_map]; simp
  intro A B C D
  constructor
  · rintro ⟨rfl, rfl⟩
    obtain ⟨h1, h2⟩ := Lup A B
    obtain ⟨h3, h4⟩ := Lup B A
    refine ⟨?_, ?_⟩
    · rw [down, h1, h2, cancel1, Multiset.sub_add_inter]
    · rw [down, h3, h4, cancel1, Multiset.sub_add_inter]
  · rintro ⟨rfl, rfl⟩
    obtain ⟨h1, h2⟩ := Ldown C D
    obtain ⟨h3, h4⟩ := Ldown D C
    refine ⟨?_, ?_⟩
    · rw [up, h1, h2, cancel2, Multiset.sub_add_inter]
    · rw [up, h3, h4, cancel2, Multiset.sub_add_inter]
