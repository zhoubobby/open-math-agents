import OMAStatements.S_mo_202601
import Mathlib

open OMA.S_mo_202601 in
theorem OMA.solution : type_of% @OMA.S_mo_202601.main := by
  have reach : ∀ (G : Type) [Group G] (a b : {g : G // g ≠ 1}), (a : G) * b = b * a →
      (commGraph G).Reachable a b := by
    intro G _ a b hab
    by_cases h : a = b
    · rw [h]
    · apply SimpleGraph.Adj.reachable
      rw [commGraph, SimpleGraph.fromRel_adj]
      exact ⟨h, Or.inl hab⟩
  constructor
  · intro G _ z hz hzc
    rw [SimpleGraph.connected_iff]
    refine ⟨fun u v => ?_, ⟨⟨z, hz⟩⟩⟩
    have hu : (commGraph G).Reachable u ⟨z, hz⟩ :=
      reach G u ⟨z, hz⟩ (Subgroup.mem_center_iff.mp hzc u)
    have hv : (commGraph G).Reachable v ⟨z, hz⟩ :=
      reach G v ⟨z, hz⟩ (Subgroup.mem_center_iff.mp hzc v)
    exact hu.trans hv.symm
  · intro H K _ _ _ _
    obtain ⟨h0, hh0⟩ := exists_ne (1 : H)
    obtain ⟨k0, hk0⟩ := exists_ne (1 : K)
    have ht : ((1 : H), k0) ≠ 1 := by
      intro h; exact hk0 (congrArg Prod.snd h)
    let t : {g : H × K // g ≠ 1} := ⟨(1, k0), ht⟩
    have hall : ∀ u : {g : H × K // g ≠ 1}, (commGraph (H × K)).Reachable u t := by
      rintro ⟨⟨h, k⟩, hu⟩
      by_cases hh : h = 1
      · subst hh
        have hk : k ≠ 1 := by intro hk; apply hu; rw [hk]; rfl
        have hm : ((h0, (1 : K)) : H × K) ≠ 1 := by
          intro h; exact hh0 (congrArg Prod.fst h)
        have r1 := reach (H × K) ⟨(1, k), hu⟩ ⟨(h0, 1), hm⟩ (by simp [Prod.ext_iff])
        have r2 := reach (H × K) ⟨(h0, 1), hm⟩ t (by simp [t, Prod.ext_iff])
        exact r1.trans r2
      · have hm : ((h, (1 : K)) : H × K) ≠ 1 := by
          intro h'; exact hh (congrArg Prod.fst h')
        have r1 := reach (H × K) ⟨(h, k), hu⟩ ⟨(h, 1), hm⟩ (by simp [Prod.ext_iff])
        have r2 := reach (H × K) ⟨(h, 1), hm⟩ t (by simp [t, Prod.ext_iff])
        exact r1.trans r2
    rw [SimpleGraph.connected_iff]
    exact ⟨fun u v => (hall u).trans (hall v).symm, ⟨t⟩⟩
