import OMAStatements.S_mo_315973
import Mathlib

open OMA.S_mo_315973 in
theorem OMA.solution : type_of% @OMA.S_mo_315973.main := by
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 ≤ p := hp.one_lt.le
  -- avoid a family of at most p - 1 values
  have avoid : ∀ (m : ℕ), m ≤ p - 1 → ∀ g : Fin m → ZMod p, ∃ c : ZMod p, ∀ r, g r ≠ c := by
    intro m hm g
    have hlt : (Finset.univ.image g).card < (Finset.univ : Finset (ZMod p)).card := by
      rw [Finset.card_univ, ZMod.card]
      calc (Finset.univ.image g).card ≤ (Finset.univ : Finset (Fin m)).card :=
            Finset.card_image_le
        _ = m := by simp
        _ < p := by omega
    obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨c, fun r hr => hc (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hr⟩)⟩
  refine ⟨?_, ?_, ?_⟩
  · intro n _ f
    have hz : ∀ i : Fin n, ∃ c : ZMod p, ∀ r : Fin (p - 1), f (finProdFinEquiv (r, i)) ≠ c :=
      fun i => avoid (p - 1) le_rfl _
    choose z hz using hz
    refine ⟨z, fun j => ?_⟩
    have hsum : (∑ i : Fin n, basisFamily p n j i * z i) = z (finProdFinEquiv.symm j).2 := by
      simp [basisFamily, Pi.single_apply]
    rw [hsum]
    intro h
    apply hz (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1
    rw [h]
    congr 1
    exact (finProdFinEquiv.apply_symm_apply j)
  · refine ⟨fun _ _ => 1, fun f => ?_⟩
    obtain ⟨c, hc⟩ := avoid (p - 1) le_rfl f
    refine ⟨fun _ => c, fun j => ?_⟩
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul]
    exact fun h => hc j h.symm
  · intro N hN v hstar
    obtain ⟨z, hz⟩ := hstar (fun j => v j 0 * ((j : ℕ) : ZMod p))
    have hlt : (z 0).val < N := lt_of_lt_of_le (ZMod.val_lt _) hN
    apply hz ⟨(z 0).val, hlt⟩
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [ZMod.natCast_zmod_val]
