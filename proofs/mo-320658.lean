import OMAStatements.S_mo_320658
import Mathlib

open OMA.S_mo_320658 in
theorem OMA.solution : type_of% @OMA.S_mo_320658.main := by
  intro K _ n blk _ M hM p
  have hdiag : ∀ A B : Matrix (Fin n) (Fin n) K, IsType blk A → IsType blk B →
      ∀ i, (A * B) i i = A i i * B i i := by
    intro A B hA hB i
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_single i (fun k _ hk => ?_) (fun h => absurd (Finset.mem_univ i) h)
    by_contra hne
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hne
    have a := (hA.1 i k h1).2
    have b := (hB.1 k i h2).2
    exact hk (le_antisymm b a)
  let S : Subalgebra K (Matrix (Fin n) (Fin n) K) :=
    { carrier := {A | IsType blk A}
      mul_mem' := by
        intro A B hA hB
        refine ⟨fun i j h => ?_, fun i j hij => ?_⟩
        · rw [Matrix.mul_apply] at h
          obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
          obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hk
          obtain ⟨a1, a2⟩ := hA.1 i k h1
          obtain ⟨b1, b2⟩ := hB.1 k j h2
          exact ⟨a1.trans b1, a2.trans b2⟩
        · rw [hdiag A B hA hB, hdiag A B hA hB, hA.2 i j hij, hB.2 i j hij]
      one_mem' := by
        refine ⟨fun i j h => ?_, fun i j _ => by simp⟩
        rw [Matrix.one_apply] at h
        split_ifs at h with hij
        · exact ⟨hij ▸ rfl, hij ▸ le_rfl⟩
        · exact absurd rfl h
      add_mem' := by
        intro A B hA hB
        refine ⟨fun i j h => ?_, fun i j hij => ?_⟩
        · rw [Matrix.add_apply] at h
          by_cases hA0 : A i j = 0
          · rw [hA0, zero_add] at h
            exact hB.1 i j h
          · exact hA.1 i j hA0
        · simp only [Matrix.add_apply, hA.2 i j hij, hB.2 i j hij]
      zero_mem' := ⟨fun i j h => absurd rfl h, fun i j _ => rfl⟩
      algebraMap_mem' := by
        intro c
        refine ⟨fun i j h => ?_, fun i j _ => ?_⟩
        · rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply] at h
          split_ifs at h with hij
          · exact ⟨hij ▸ rfl, hij ▸ le_rfl⟩
          · simp at h
        · simp [Algebra.algebraMap_eq_smul_one] }
  have hle : Algebra.adjoin K {M} ≤ S := Algebra.adjoin_le (Set.singleton_subset_iff.mpr hM)
  exact hle (Polynomial.aeval_mem_adjoin_singleton K M)
