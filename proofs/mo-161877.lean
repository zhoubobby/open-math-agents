import OMAStatements.S_mo_161877
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_161877.main := by
  rintro ⟨f, hf⟩
  have hA5 : ∀ σ : Equiv.Perm (Fin 5), Equiv.Perm.sign σ = 1 → σ ^ 4 = 1 → σ ^ 2 = 1 := by
    decide +kernel
  have hC2 : ∀ c : Multiplicative (ZMod 2), c ^ 2 = 1 := by decide
  have hsq : f (DihedralGroup.r 1) ^ 2 = 1 := by
    have h4 : f (DihedralGroup.r 1) ^ 4 = 1 := by
      rw [← map_pow]
      have : (DihedralGroup.r 1 : DihedralGroup 4) ^ 4 = 1 := by decide
      rw [this, map_one]
    set p := f (DihedralGroup.r 1)
    rw [Prod.ext_iff] at h4 ⊢
    refine ⟨by simpa using hC2 p.1, ?_⟩
    have h4σ : (p.2 : Equiv.Perm (Fin 5)) ^ 4 = 1 := by
      have := congrArg Subtype.val h4.2
      simpa using this
    apply Subtype.ext
    simpa using hA5 _ (Equiv.Perm.mem_alternatingGroup.mp p.2.2) h4σ
  have : (DihedralGroup.r 1 : DihedralGroup 4) ^ 2 = 1 := by
    apply hf
    rw [map_pow, hsq, map_one]
  exact absurd this (by decide)
