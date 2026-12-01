import OMAStatements.S_mo_138162
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_138162.main := by
  intro n m A₀ P A _ hx
  obtain ⟨x0, hx0⟩ := hx
  classical
  let a : Fin m → (Fin n × Fin n → ℝ) := fun i p => A i p.1 p.2
  obtain ⟨s, hli, hmax⟩ := exists_maximal_linearIndepOn ℝ a
  let S : Finset (Fin m) := Finset.univ.filter (fun i => i ∈ s)
  have hSs : ((S : Set (Fin m))) = s := by ext i; simp [S]
  have hliS : LinearIndepOn ℝ a (S : Set (Fin m)) := by rw [hSs]; exact hli
  let B : Matrix (Fin n × Fin n) S ℝ := fun p i => A i p.1 p.2
  have hBv : ∀ z : S → ℝ, B *ᵥ z = ∑ i : S, z i • a i := by
    intro z; funext p
    simp [Matrix.mulVec, dotProduct, B, a, Finset.sum_apply, mul_comm]
  have hBinj : ∀ z : S → ℝ, B *ᵥ z = 0 → z = 0 := by
    intro z hz
    rw [hBv] at hz
    have := (Fintype.linearIndependent_iff.mp hliS) z hz
    funext i; exact this i
  have hdet : IsUnit (Bᵀ * B).det := by
    rw [isUnit_iff_ne_zero]
    intro h
    obtain ⟨z, hz0, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    apply hz0
    apply hBinj
    have h1 : z ⬝ᵥ ((Bᵀ * B) *ᵥ z) = 0 := by rw [hz]; simp
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h1
    exact dotProduct_self_eq_zero.mp h1
  have himg : a '' s = Set.range (fun i : S => a i) := by
    ext y; constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, by simp [S, hi]⟩, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, (Finset.mem_filter.mp i.2).2, rfl⟩
  have hspan : ∀ j, a j ∈ Submodule.span ℝ (Set.range (fun i : S => a i)) := by
    intro j
    by_cases hj : j ∈ s
    · exact Submodule.subset_span ⟨⟨j, by simp [S, hj]⟩, rfl⟩
    · obtain ⟨c, hc, hmem⟩ := hmax j hj
      rw [himg] at hmem
      have := Submodule.smul_mem _ c⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  let t : Fin n × Fin n → ℝ := fun p => (P - A₀) p.1 p.2
  have ht : t = ∑ j, x0 j • a j := by
    funext p
    simp only [t, a, ← hx0, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp [Matrix.sum_apply]
  have htmem : t ∈ Submodule.span ℝ (Set.range (fun i : S => a i)) := by
    rw [ht]; exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (hspan j))
  obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp htmem
  have hBy : B *ᵥ y = t := by rw [hBv, hy]
  let x : Fin m → ℝ := fun i => if h : i ∈ S then y ⟨i, h⟩ else 0
  have hxy : ∀ i : S, x i = y i := fun i => by simp [x, i.2]
  refine ⟨S, x, ?_⟩
  intro B'
  refine ⟨hdet, ?_, ?_, ?_⟩
  · intro i
    change x i = (((Bᵀ * B)⁻¹ * Bᵀ) *ᵥ t) i
    rw [hxy, ← hBy, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mulVec]
  · intro i hi; simp [x, hi]
  · have hsum : ∑ i, x i • A i = ∑ i : S, y i • A i := by
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [x, hi])]
      rw [← Finset.sum_coe_sort S]
      exact Finset.sum_congr rfl (fun i _ => by rw [hxy])
    rw [hsum]
    ext p q
    have h1 := congrFun hy (p, q)
    have h2 : ∑ i : S, y i * A i p q = P p q - A₀ p q := by
      simpa [Finset.sum_apply, a, t] using h1
    rw [Matrix.add_apply, Matrix.sum_apply]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [h2]; ring
