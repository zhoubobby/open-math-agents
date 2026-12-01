import OMAStatements.S_mo_66958
import Mathlib

open scoped MatrixGroups in
theorem OMA.solution : type_of% @OMA.S_mo_66958.main := by
  intro N hN W hW
  have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  let u : SL(2, ℤ) := ⟨!![1, (N : ℤ); 0, 1], by simp [Matrix.det_fin_two]⟩
  let l : SL(2, ℤ) := ⟨!![1, 0; (N : ℤ), 1], by simp [Matrix.det_fin_two]⟩
  have hu : u ∈ CongruenceSubgroup.Gamma N := by
    rw [CongruenceSubgroup.Gamma_mem]; simp [u]
  have hl : l ∈ CongruenceSubgroup.Gamma N := by
    rw [CongruenceSubgroup.Gamma_mem]; simp [l]
  have hU : ∀ v ∈ W, (![(N : ℚ) * v 1, 0] : Fin 2 → ℚ) ∈ W := by
    intro v hv
    have h := W.sub_mem (hW u hu v hv) hv
    convert h using 1
    funext i; fin_cases i <;> simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hL : ∀ v ∈ W, (![0, (N : ℚ) * v 0] : Fin 2 → ℚ) ∈ W := by
    intro v hv
    have h := W.sub_mem (hW l hl v hv) hv
    convert h using 1
    funext i; fin_cases i <;> simp [l, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have he0 : ∀ c : ℚ, c ≠ 0 → (![c, 0] : Fin 2 → ℚ) ∈ W → (![1, 0] : Fin 2 → ℚ) ∈ W := by
    intro c hc h
    convert W.smul_mem c⁻¹ h using 1
    funext i; fin_cases i <;> simp [hc]
  have he1 : ∀ c : ℚ, c ≠ 0 → (![0, c] : Fin 2 → ℚ) ∈ W → (![0, 1] : Fin 2 → ℚ) ∈ W := by
    intro c hc h
    convert W.smul_mem c⁻¹ h using 1
    funext i; fin_cases i <;> simp [hc]
  have h01 : (![1, 0] : Fin 2 → ℚ) ∈ W → (![0, 1] : Fin 2 → ℚ) ∈ W := by
    intro h
    exact he1 ((N : ℚ) * (![1, 0] : Fin 2 → ℚ) 0) (by simpa using hNq) (hL _ h)
  have h10 : (![0, 1] : Fin 2 → ℚ) ∈ W → (![1, 0] : Fin 2 → ℚ) ∈ W := by
    intro h
    exact he0 ((N : ℚ) * (![0, 1] : Fin 2 → ℚ) 1) (by simpa using hNq) (hU _ h)
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hboth : (![1, 0] : Fin 2 → ℚ) ∈ W ∧ (![0, 1] : Fin 2 → ℚ) ∈ W := by
    by_cases h1 : v 1 = 0
    · have h0 : v 0 ≠ 0 := by
        intro h0; apply hv0; funext i; fin_cases i <;> simp [h0, h1]
      have := he1 _ (mul_ne_zero hNq h0) (hL v hv)
      exact ⟨h10 this, this⟩
    · have := he0 _ (mul_ne_zero hNq h1) (hU v hv)
      exact ⟨this, h01 this⟩
  rw [Submodule.eq_top_iff']
  intro x
  have hx : x = x 0 • (![1, 0] : Fin 2 → ℚ) + x 1 • (![0, 1] : Fin 2 → ℚ) := by
    funext i; fin_cases i <;> simp
  rw [hx]
  exact W.add_mem (W.smul_mem _ hboth.1) (W.smul_mem _ hboth.2)
