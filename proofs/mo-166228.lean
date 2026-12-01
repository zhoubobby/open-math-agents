import OMAStatements.S_mo_166228
import Mathlib

open OMA.S_mo_166228 in
theorem OMA.solution : type_of% @OMA.S_mo_166228.main := by
  have key : ∀ (a b c : ℝ) (S : Set (ℝ × ℝ)) (p : ℝ × ℝ),
      (∀ q ∈ S, c ≤ a * q.1 + b * q.2) → a * p.1 + b * p.2 < c → p ∉ convexHull ℝ S := by
    intro a b c S p hS hp hmem
    have hconv : Convex ℝ {q : ℝ × ℝ | c ≤ a * q.1 + b * q.2} :=
      convex_halfSpace_ge (f := fun q : ℝ × ℝ => a * q.1 + b * q.2)
        ⟨fun x y => by simp only [Prod.fst_add, Prod.snd_add]; ring,
         fun s x => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring⟩ c
    have := convexHull_min hS hconv hmem
    have h2 : c ≤ a * p.1 + b * p.2 := this
    linarith
  have mid : ∀ (S : Set (ℝ × ℝ)) (x y : ℝ × ℝ), x ∈ S → y ∈ S →
      ((x.1 + y.1) / 2, (x.2 + y.2) / 2) ∈ convexHull ℝ S := by
    intro S x y hx hy
    apply segment_subset_convexHull hx hy
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext <;> simp <;> ring
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    refine ⟨hp, ?_⟩
    simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine key 1 1 1 _ _ ?_ (by norm_num)
      intro q hq
      simp only [G₁, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with ⟨rfl | rfl | rfl | rfl, hne⟩ <;> (try norm_num at hne) <;> norm_num
    · refine key (-1) 1 0 _ _ ?_ (by norm_num)
      intro q hq
      simp only [G₁, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with ⟨rfl | rfl | rfl | rfl, hne⟩ <;> (try norm_num at hne) <;> norm_num
    · refine key (-1) (-1) (-1) _ _ ?_ (by norm_num)
      intro q hq
      simp only [G₁, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with ⟨rfl | rfl | rfl | rfl, hne⟩ <;> (try norm_num at hne) <;> norm_num
    · refine key 1 (-1) 0 _ _ ?_ (by norm_num)
      intro q hq
      simp only [G₁, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with ⟨rfl | rfl | rfl | rfl, hne⟩ <;> (try norm_num at hne) <;> norm_num
  · intro p hp
    refine ⟨hp, ?_⟩
    simp only [G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine key 1 1 3 _ _ ?_ (by norm_num)
      intro q hq
      simp only [G₂, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with ⟨rfl | rfl | rfl | rfl, hne⟩ <;> (try norm_num at hne) <;> norm_num
    · refine key (-1) 1 (-2) _ _ ?_ (by norm_num)
      intro q hq
      simp only [G₂, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with ⟨rfl | rfl | rfl | rfl, hne⟩ <;> (try norm_num at hne) <;> norm_num
    · refine key (-1) (-1) (-3) _ _ ?_ (by norm_num)
      intro q hq
      simp only [G₂, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with ⟨rfl | rfl | rfl | rfl, hne⟩ <;> (try norm_num at hne) <;> norm_num
    · refine key 1 (-1) 2 _ _ ?_ (by norm_num)
      intro q hq
      simp only [G₂, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with ⟨rfl | rfl | rfl | rfl, hne⟩ <;> (try norm_num at hne) <;> norm_num
  · intro p hp hc
    apply hc.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · have := mid ((G₁ ∪ G₂) \ {((1 : ℝ), (0 : ℝ))}) (0, 0) (2, 0)
        (by simp [G₁, G₂]) (by simp [G₁, G₂])
      norm_num at this; exact this
    · have := mid ((G₁ ∪ G₂) \ {((1 : ℝ), (1 : ℝ))}) (0, 1) (2, 1)
        (by simp [G₁, G₂]) (by simp [G₁, G₂])
      norm_num at this; exact this
    · have := mid ((G₁ ∪ G₂) \ {((2 : ℝ), (0 : ℝ))}) (1, 0) (3, 0)
        (by simp [G₁, G₂]) (by simp [G₁, G₂])
      norm_num at this; exact this
    · have := mid ((G₁ ∪ G₂) \ {((2 : ℝ), (1 : ℝ))}) (1, 1) (3, 1)
        (by simp [G₁, G₂]) (by simp [G₁, G₂])
      norm_num at this; exact this
