import OMAStatements.S_mo_238647
import Mathlib

/-- Choose the vectors one at a time. The map `V_k → ℝ^k`, `v ↦ (⟨e_j, v⟩)_{j<k}`, has a nonzero kernel because
`dim V_k ≥ k + 1`; a unit vector of that kernel is `e_k`. An orthonormal family of `n` vectors is a basis. -/
theorem OMA.solution : type_of% @OMA.S_mo_238647.main := by
  intro n hn V hV
  have step : ∀ k : ℕ, ∃ e : ℕ → EuclideanSpace ℝ (Fin n), ∀ i (hi : i < n), i < k →
      e i ∈ V ⟨i, hi⟩ ∧ ‖e i‖ = 1 ∧ ∀ j, j < i → inner ℝ (e j) (e i) = 0 := by
    intro k
    induction k with
    | zero => exact ⟨fun _ => 0, fun i hi h => absurd h (Nat.not_lt_zero i)⟩
    | succ k ih =>
      obtain ⟨e, he⟩ := ih
      by_cases hk : k < n
      · let f : V ⟨k, hk⟩ →ₗ[ℝ] (Fin k → ℝ) :=
          LinearMap.pi (fun j => (innerₛₗ ℝ (e j)).comp (V ⟨k, hk⟩).subtype)
        have hlt : Module.finrank ℝ (Fin k → ℝ) < Module.finrank ℝ (V ⟨k, hk⟩) := by
          rw [Module.finrank_fin_fun]
          exact hV ⟨k, hk⟩
        have hex : ∃ v : V ⟨k, hk⟩, v ≠ 0 ∧ f v = 0 := by
          by_contra hcon
          have hinj : Function.Injective f := (injective_iff_map_eq_zero f).mpr (fun v hv => by
            by_contra hne
            exact hcon ⟨v, hne, hv⟩)
          exact absurd (LinearMap.finrank_le_finrank_of_injective hinj) (not_le.mpr hlt)
        obtain ⟨v, hv0, hfv⟩ := hex
        have hv0' : (v : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun h => hv0 (Subtype.ext h)
        have horth : ∀ j, j < k → inner ℝ (e j) (v : EuclideanSpace ℝ (Fin n)) = 0 := by
          intro j hj
          have h1 := congrFun hfv ⟨j, hj⟩
          first
            | exact h1
            | simpa [f] using h1
        refine ⟨Function.update e k
          ((‖(v : EuclideanSpace ℝ (Fin n))‖⁻¹ : ℝ) • (v : EuclideanSpace ℝ (Fin n))), ?_⟩
        intro i hi hik
        by_cases hik' : i = k
        · subst hik'
          rw [Function.update_self]
          refine ⟨Submodule.smul_mem _ _ v.2, ?_, fun j hj => ?_⟩
          · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0')]
          · rw [Function.update_of_ne (Nat.ne_of_lt hj), inner_smul_right, horth j hj, mul_zero]
        · have hlt' : i < k := by omega
          rw [Function.update_of_ne hik']
          obtain ⟨h1, h2, h3⟩ := he i hi hlt'
          refine ⟨h1, h2, fun j hj => ?_⟩
          rw [Function.update_of_ne (by omega : j ≠ k)]
          exact h3 j hj
      · exact ⟨e, fun i hi hik => he i hi (by omega)⟩
  obtain ⟨e, he⟩ := step n
  have hon : Orthonormal ℝ (fun i : Fin n => e i) := by
    rw [orthonormal_iff_ite]
    intro i j
    beta_reduce
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, real_inner_self_eq_norm_sq, (he i i.isLt i.isLt).2.1]
      norm_num
    · rw [if_neg hij]
      have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
      rcases lt_or_gt_of_ne hne with h | h
      · exact (he j j.isLt j.isLt).2.2 i h
      · rw [real_inner_comm]
        exact (he i i.isLt i.isLt).2.2 j h
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hcard : Fintype.card (Fin n) = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin]
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range (fun i : Fin n => e i)) := by
    have hb := (basisOfOrthonormalOfCardEqFinrank hon hcard).span_eq
    rw [coe_basisOfOrthonormalOfCardEqFinrank] at hb
    exact hb.ge
  refine ⟨OrthonormalBasis.mk hon hsp, fun i => ?_⟩
  rw [OrthonormalBasis.coe_mk]
  exact (he i i.isLt i.isLt).1
