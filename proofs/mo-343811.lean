import OMAStatements.S_mo_343811
import Mathlib

open scoped commutatorElement in
theorem OMA.solution : type_of% @OMA.S_mo_343811.main := by
  refine ⟨fun G _ => ?_, ?_⟩
  · have conv : ∀ x y : G, ⁅⁅x, y⁆, y⁆ = ⁅x * y * x⁻¹, y⁆ := by
      intro x y; simp only [commutatorElement_def]; group
    constructor
    · intro h x y
      have hy : y ∈ Subgroup.normalClosure ({y} : Set G) :=
        Subgroup.subset_normalClosure (Set.mem_singleton y)
      have hxy : x * y * x⁻¹ ∈ Subgroup.normalClosure ({y} : Set G) :=
        Subgroup.normalClosure_normal.conj_mem y hy x
      rw [conv, commutatorElement_eq_one_iff_mul_comm]
      exact h y _ hxy _ hy
    · intro h g
      have key : ∀ x y : G, (x * y * x⁻¹) * y = y * (x * y * x⁻¹) := by
        intro x y
        have hk := h x y
        rwa [conv, commutatorElement_eq_one_iff_mul_comm] at hk
      let S := Group.conjugatesOfSet ({g} : Set G)
      have hS : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a := by
        intro a ha b hb
        rw [Group.mem_conjugatesOfSet_iff] at ha hb
        obtain ⟨g1, hg1, hca⟩ := ha
        obtain ⟨g2, hg2, hcb⟩ := hb
        rw [Set.mem_singleton_iff] at hg1 hg2
        rw [hg1] at hca
        rw [hg2] at hcb
        obtain ⟨c, rfl⟩ := isConj_iff.mp hca
        obtain ⟨d, rfl⟩ := isConj_iff.mp hcb
        have k := key (c⁻¹ * d) g
        calc c * g * c⁻¹ * (d * g * d⁻¹)
            = c * (g * ((c⁻¹ * d) * g * (c⁻¹ * d)⁻¹)) * c⁻¹ := by group
          _ = c * (((c⁻¹ * d) * g * (c⁻¹ * d)⁻¹) * g) * c⁻¹ := by rw [k]
          _ = d * g * d⁻¹ * (c * g * c⁻¹) := by group
      have hc1 : Subgroup.normalClosure ({g} : Set G) ≤ Subgroup.centralizer S := by
        show Subgroup.closure S ≤ _
        rw [Subgroup.closure_le]
        intro a ha
        rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
        intro b hb
        exact hS b hb a ha
      have hc2 : Subgroup.normalClosure ({g} : Set G) ≤
          Subgroup.centralizer (Subgroup.normalClosure ({g} : Set G) : Set G) := by
        show Subgroup.closure S ≤ _
        rw [Subgroup.closure_le]
        intro s hs
        rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
        intro t ht
        exact (Subgroup.mem_centralizer_iff.mp (hc1 ht) s hs).symm
      intro a ha b hb
      exact Subgroup.mem_centralizer_iff.mp (hc2 hb) a ha
  · refine ⟨QuaternionGroup 2, inferInstance, by decide, QuaternionGroup.a 1,
      QuaternionGroup.xa 0, by decide⟩
