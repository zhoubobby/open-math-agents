import OMAStatements.S_mo_355519
import Mathlib

open OMA.S_mo_355519

theorem OMA.solution : type_of% @OMA.S_mo_355519.main := by
  intro I J X _ _ U V
  refine ⟨fun s => ?_, fun s t => ?_, fun s => ?_, fun s t hs ht => ?_⟩
  · simp only [Face, Finset.forall_mem_image, Set.mem_inter_iff]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, fun p hp => (hx p hp).1, fun p hp => (hx p hp).2⟩
    · rintro ⟨x, h1, h2⟩
      exact ⟨x, fun p hp => ⟨h1 hp, h2 hp⟩⟩
  · simp only [Face]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, fun i hi => hx (Sum.inl i) (Finset.inl_mem_disjSum.mpr hi),
        fun j hj => hx (Sum.inr j) (Finset.inr_mem_disjSum.mpr hj)⟩
    · rintro ⟨x, h1, h2⟩
      refine ⟨x, fun a ha => ?_⟩
      cases a with
      | inl i => exact h1 i (Finset.inl_mem_disjSum.mp ha)
      | inr j => exact h2 j (Finset.inr_mem_disjSum.mp ha)
  · intro p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  · constructor
    · ext i
      simp only [Finset.mem_image, Finset.mem_product]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨ha, _⟩, rfl⟩; exact ha
      · intro hi; obtain ⟨j, hj⟩ := ht; exact ⟨(i, j), ⟨hi, hj⟩, rfl⟩
    · ext j
      simp only [Finset.mem_image, Finset.mem_product]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨_, hb⟩, rfl⟩; exact hb
      · intro hj; obtain ⟨i, hi⟩ := hs; exact ⟨(i, j), ⟨hi, hj⟩, rfl⟩
