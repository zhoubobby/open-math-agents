import OMAStatements.S_mo_137321
import Mathlib

open Matrix OMA.S_mo_137321

theorem OMA.solution : type_of% @OMA.S_mo_137321.main := by
  intro m n A b
  have key : ∀ x : Fin n → ℤ, feasible A b x → (fun i => (x i : ℝ)) ∈ realPoints A b := by
    intro x hx i
    have h1 := RingHom.map_mulVec (Int.castRingHom ℝ) A x i
    simp only [eq_intCast, Int.coe_castRingHom] at h1
    have h2 : (A.map (Int.cast : ℤ → ℝ) *ᵥ (fun j => (x j : ℝ))) i = ((A *ᵥ x) i : ℝ) := by
      rw [h1]; rfl
    rw [h2]
    exact_mod_cast hx i
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    unfold search
    rw [decide_eq_true_iff]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨_, hw⟩
    · rintro ⟨x, hx⟩
      have hb : ∀ i, |x i| ≤ (B : ℤ) := by
        intro i
        have := hB _ (key x hx) i
        exact_mod_cast this
      refine ⟨fun i => ⟨(x i + B).toNat, ?_⟩, ?_⟩
      · have := abs_le.mp (hb i)
        omega
      · have : latticePoint B (fun i => ⟨(x i + B).toNat, by have := abs_le.mp (hb i); omega⟩) = x := by
          funext i
          have := abs_le.mp (hb i)
          simp only [latticePoint]
          omega
        rw [this]; exact hx
  · intro hb
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hb
    refine ⟨⌈r⌉₊, fun x hx i => ?_⟩
    have h1 := hr hx
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 : ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
    rw [Real.norm_eq_abs] at h2
    linarith [Nat.le_ceil r]
  · intro B U V hUV hU hV hB x hx i
    have mono : ∀ W : Matrix (Fin n) (Fin m) ℝ, (∀ i j, 0 ≤ W i j) →
        ∀ i, (W *ᵥ (A.map (Int.cast : ℤ → ℝ) *ᵥ x)) i ≤ (W *ᵥ (fun j => (b j : ℝ))) i := by
      intro W hW i
      simp only [mulVec, dotProduct]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx j) (hW i j)
    have e1 : U *ᵥ (A.map (Int.cast : ℤ → ℝ) *ᵥ x) = x := by
      rw [mulVec_mulVec, hU, one_mulVec]
    have e2 : V *ᵥ (A.map (Int.cast : ℤ → ℝ) *ᵥ x) = -x := by
      rw [mulVec_mulVec, hV, neg_mulVec, one_mulVec]
    have a1 := mono U (fun i j => (hUV i j).1) i
    have a2 := mono V (fun i j => (hUV i j).2) i
    rw [e1] at a1
    rw [e2] at a2
    simp only [Pi.neg_apply] at a2
    rw [abs_le]
    constructor <;> linarith [(hB i).1, (hB i).2]
