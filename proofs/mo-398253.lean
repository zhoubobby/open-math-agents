import OMAStatements.S_mo_398253
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_398253.main := by
  intro F _ V _ _ _ k α halt hdim
  have hskew : ∀ i u w, α i u w = -α i w u := by
    intro i u w
    have := halt i (u + w)
    simp only [map_add, LinearMap.add_apply, halt i u, halt i w, zero_add, add_zero] at this
    linear_combination this
  have hpos : 0 < Module.finrank F V := by omega
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  let L : V →ₗ[F] (Fin k → F) := LinearMap.pi (fun i => α i x)
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  have hrange : Module.finrank F (LinearMap.range L) ≤ k := by
    have := Submodule.finrank_le (R := F) (M := Fin k → F) (LinearMap.range L)
    simpa using this
  have hK : 2 ≤ Module.finrank F (LinearMap.ker L) := by omega
  have hnot : ¬ LinearMap.ker L ≤ Submodule.span F {x} := by
    intro hle
    have h1 := Submodule.finrank_mono hle
    have h2 := finrank_span_le_card (R := F) ({x} : Set V)
    simp at h2
    omega
  obtain ⟨y, hyK, hyx⟩ := SetLike.not_le_iff_exists.mp hnot
  have hxy : ∀ i, α i x y = 0 := by
    intro i
    have := congrFun (LinearMap.mem_ker.mp hyK) i
    simpa [L] using this
  have hli : LinearIndependent F ![x, y] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    by_cases ht : t = 0
    · subst ht
      simp at hst
      exact ⟨hst.resolve_right hx, rfl⟩
    · exfalso
      apply hyx
      have : y = (-(s / t)) • x := by
        have h' : t • y = -(s • x) := eq_neg_of_add_eq_zero_right hst
        calc y = t⁻¹ • (t • y) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
          _ = (-(s / t)) • x := by
            rw [h', smul_neg, smul_smul, ← neg_smul, div_eq_inv_mul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
  have hrange2 : Set.range ![x, y] = {x, y} := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  refine ⟨Submodule.span F {x, y}, ?_, ?_⟩
  · rw [← hrange2, finrank_span_eq_card hli]; simp
  · intro i u hu w hw
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hu
    obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hw
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      halt i x, halt i y, hxy i, hskew i y x]
    simp
