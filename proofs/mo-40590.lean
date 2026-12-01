import OMAStatements.S_mo_40590
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_40590.main) := by
  intro h
  let K : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := (ContinuousLinearMap.inl ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ ℂ)
  have hK : ∀ v : ℂ × ℂ, K v = (v.2, 0) := fun v => rfl
  have hcomp : IsCompactOperator K := by
    have := (isCompactOperator_id (E := ℂ × ℂ)).clm_comp K
    simpa using this
  have hinj : Function.Injective (ContinuousLinearMap.id ℂ (ℂ × ℂ) + K) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ hv
    change ((a, b) + K (a, b)) = ((c, d) + K (c, d)) at hv
    rw [hK, hK] at hv
    simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq] at hv
    obtain ⟨h1, h2⟩ := hv
    subst h2
    simp only [Prod.mk.injEq, and_true]
    linear_combination h1
  obtain ⟨L, hL1, hL2, hLn⟩ := h (ℂ × ℂ) K hcomp hinj
  -- spectrum of K is {0}
  have hspec : spectrum ℂ K = {0} := by
    ext z
    rw [Set.mem_singleton_iff, spectrum.mem_iff]
    constructor
    · intro hz
      by_contra hz0
      apply hz
      refine ⟨⟨algebraMap ℂ _ z - K, z⁻¹ • (1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) + (z⁻¹ ^ 2) • K, ?_, ?_⟩, rfl⟩
      · ext <;> simp [hK, Algebra.algebraMap_eq_smul_one] <;> field_simp <;> ring
      · ext <;> simp [hK, Algebra.algebraMap_eq_smul_one] <;> field_simp <;> ring
    · rintro rfl ⟨u, hu⟩
      have h0 : (u : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (1, 0) = 0 := by
        rw [hu]; simp [hK]
      have h2 : ((u⁻¹ : ((ℂ × ℂ) →L[ℂ] (ℂ × ℂ))ˣ) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))
          ((u : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (1, 0)) = (1, 0) := by
        rw [← ContinuousLinearMap.mul_apply, Units.inv_mul]; rfl
      rw [h0, map_zero] at h2
      have := congrArg Prod.fst h2
      simp at this
  rw [hspec, Metric.infDist_singleton, dist_eq_norm] at hLn
  norm_num at hLn
  -- but L (1, -1) = (2, -1)
  have hv : (ContinuousLinearMap.id ℂ (ℂ × ℂ) + K) (2, -1) = (1, -1) := by
    simp [hK]; norm_num
  have hLv : L (1, -1) = (2, -1) := by
    have := congrArg (fun f : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) => f (2, -1)) hL1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
    rw [hv] at this
    exact this
  have hb := L.le_opNorm (1, -1)
  rw [hLv, hLn] at hb
  simp [Prod.norm_def] at hb
  try norm_num at hb
