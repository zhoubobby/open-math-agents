import OMAStatements.S_mo_372406
import Mathlib


theorem OMA.solution : type_of% @OMA.S_mo_372406.main := by
  have hhalf : ‖(((1 / 2 : ℝ)) : AddCircle (1 : ℝ))‖ = 1 / 2 := by
    rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr (by norm_num)]
    norm_num
  have hkey : ∀ y : AddCircle (1 : ℝ), ‖y‖ < 1 / 4 → (2 : ℕ) • y = 0 → y = 0 := by
    intro y hy h2
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective y
    change (((2 : ℕ) • r : ℝ) : AddCircle (1 : ℝ)) = 0 at h2
    rw [AddCircle.coe_eq_zero_iff] at h2
    obtain ⟨n, hn⟩ := h2
    simp only [zsmul_eq_mul, mul_one, nsmul_eq_mul, Nat.cast_ofNat] at hn
    rcases Int.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have : r = (m : ℝ) := by rw [hm] at hn; push_cast at hn; linarith
      change ((r : ℝ) : AddCircle (1 : ℝ)) = 0
      rw [this, AddCircle.coe_eq_zero_iff]
      exact ⟨m, by simp⟩
    · exfalso
      have : r = 1 / 2 + (m : ℝ) := by rw [hm] at hn; push_cast at hn; linarith
      change ‖((r : ℝ) : AddCircle (1 : ℝ))‖ < 1 / 4 at hy
      rw [this, AddCircle.coe_add] at hy
      have hm0 : ((m : ℝ) : AddCircle (1 : ℝ)) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m, by simp⟩
      rw [hm0, add_zero, hhalf] at hy
      norm_num at hy
  refine ⟨fun x => (2 : ℕ) • x, ?_, ?_, ?_⟩
  · exact (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) 2).isCoveringMap
  · intro a b hab
    simp only []
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, ← AddCircle.coe_sub, ← AddCircle.coe_nsmul,
      (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr (by
        rw [nsmul_eq_mul, abs_mul]; norm_num; linarith),
      (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr (by norm_num; linarith),
      nsmul_eq_mul, abs_mul]
    norm_num
  · intro x γ hγ hf heq
    let g : unitInterval → AddCircle (1 : ℝ) := fun t => γ t - γ 0 - ((((t : ℝ) / 2 : ℝ)) : AddCircle (1 : ℝ))
    have hg2 : ∀ t, (2 : ℕ) • g t = 0 := by
      intro t
      have e1 := hf t
      have e0 := hf 0
      simp only at e1 e0
      simp only [g, smul_sub]
      rw [e1, e0, ← AddCircle.coe_nsmul]
      simp only [nsmul_eq_mul, Nat.cast_ofNat, Set.Icc.coe_zero, AddCircle.coe_zero, add_zero]
      rw [show (2 : ℝ) * ((t : ℝ) / 2) = t by ring]
      abel
    have hgc : Continuous g :=
      (hγ.sub continuous_const).sub
        (continuous_quotient_mk'.comp (continuous_subtype_val.div_const 2))
    let S : Set unitInterval := {t | g t = 0}
    have hS0 : (0 : unitInterval) ∈ S := by
      show g 0 = 0
      simp [g]
    have hclosed : IsClosed S := isClosed_eq hgc continuous_const
    have hopen : IsOpen S := by
      rw [isOpen_iff_mem_nhds]
      intro t ht
      have : g ⁻¹' Metric.ball 0 (1 / 4) ∈ nhds t := by
        apply hgc.continuousAt.preimage_mem_nhds
        apply Metric.isOpen_ball.mem_nhds
        rw [show g t = 0 from ht]
        exact Metric.mem_ball_self (by norm_num)
      refine Filter.mem_of_superset this fun s hs => ?_
      exact hkey (g s) (mem_ball_zero_iff.mp hs) (hg2 s)
    have huniv : S = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, hS0⟩
    have h1 : g 1 = 0 := by
      have : (1 : unitInterval) ∈ S := huniv ▸ Set.mem_univ _
      exact this
    simp only [g, heq, sub_self, Set.Icc.coe_one, zero_sub, neg_eq_zero] at h1
    have := congrArg norm h1
    rw [show ((1 : ℝ) / 2) = (1 / 2 : ℝ) from rfl, hhalf, norm_zero] at this
    norm_num at this
