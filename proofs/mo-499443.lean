import OMAStatements.S_mo_499443
import Mathlib

open OMA.S_mo_499443 in
theorem OMA.solution : type_of% @OMA.S_mo_499443.main := by
  intro R _
  have hle : ∀ (z : R) (k : ℕ), z ^ k = 0 → nilpotencyClass z ≤ k := by
    intro z k hk
    unfold nilpotencyClass
    exact Nat.sInf_le hk
  have hdeg_nil : ∀ z : R, IsNilpotent z → deg z = (nilpotencyClass z : ℕ∞) := by
    intro z hz; unfold deg; rw [if_pos hz]
  have hdeg_not : ∀ z : R, ¬ IsNilpotent z → deg z = ⊤ := by
    intro z hz; unfold deg; rw [if_neg hz]
  have hcast : ∀ c : ℕ, ((c : ℕ∞) - 1) = ((c - 1 : ℕ) : ℕ∞) := by
    intro c; rw [ENat.coe_sub]; rfl
  have hneg_class : ∀ z : R, IsNilpotent z → nilpotencyClass (-z) = nilpotencyClass z := by
    intro z hz
    have hz' : IsNilpotent (-z) := isNilpotent_neg_iff.mpr hz
    apply le_antisymm
    · apply hle
      rw [neg_pow, pow_nilpotencyClass hz, mul_zero]
    · apply hle
      have h0 := pow_nilpotencyClass hz'
      set c := nilpotencyClass (-z)
      calc z ^ c = (-(-z)) ^ c := by rw [neg_neg]
        _ = (-1) ^ c * (-z) ^ c := neg_pow _ _
        _ = 0 := by rw [h0, mul_zero]
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y z => ?_⟩
  · constructor
    · intro h
      unfold de at h
      by_cases hn : IsNilpotent (x - y)
      · rw [hdeg_nil _ hn, hcast] at h
        have hc : nilpotencyClass (x - y) ≤ 1 := by
          have : nilpotencyClass (x - y) - 1 = 0 := by exact_mod_cast h
          omega
        have hp := pow_nilpotencyClass hn
        have h1 : (x - y) ^ 1 = 0 := pow_eq_zero_of_le hc hp
        rw [pow_one] at h1
        exact sub_eq_zero.mp h1
      · rw [hdeg_not _ hn] at h
        simp at h
    · intro h
      subst h
      unfold de
      rw [sub_self, hdeg_nil 0 IsNilpotent.zero, hcast]
      have : nilpotencyClass (0 : R) ≤ 1 := hle 0 1 (by simp)
      have : nilpotencyClass (0 : R) - 1 = 0 := by omega
      rw [this]; rfl
  · unfold de
    have e : y - x = -(x - y) := by abel
    rw [e]
    by_cases hn : IsNilpotent (x - y)
    · rw [hdeg_nil _ hn, hdeg_nil _ (isNilpotent_neg_iff.mpr hn), hneg_class _ hn]
    · rw [hdeg_not _ hn, hdeg_not _ (fun h => hn (isNilpotent_neg_iff.mp h))]
  · unfold de
    have e : x - z = (x - y) + (y - z) := by abel
    by_cases ha : IsNilpotent (x - y)
    · by_cases hb : IsNilpotent (y - z)
      · rw [hdeg_nil _ ha, hdeg_nil _ hb, hcast, hcast]
        set m := nilpotencyClass (x - y)
        set n := nilpotencyClass (y - z)
        have hm := pow_nilpotencyClass ha
        have hn := pow_nilpotencyClass hb
        have hsum : (x - z) ^ (m + n - 1) = 0 ∨ m + n = 0 := by
          rcases Nat.eq_zero_or_pos (m + n) with h0 | h0
          · exact Or.inr h0
          · left
            rw [e]
            exact Commute.add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero (Commute.all _ _) hm hn
              (by omega)
        have hxz : IsNilpotent (x - z) := by
          rcases hsum with h | h
          · exact ⟨_, h⟩
          · have h0 : m = 0 := by omega
            have : (x - y) ^ 0 = 0 := h0 ▸ hm
            rw [pow_zero] at this
            exact ⟨0, by
              have hs : ∀ t : R, t = 0 := fun t => by rw [← mul_one t, this, mul_zero]
              exact hs _⟩
        rw [hdeg_nil _ hxz, hcast]
        have hc : nilpotencyClass (x - z) ≤ m + n - 1 ∨ m + n = 0 := by
          rcases hsum with h | h
          · exact Or.inl (hle _ _ h)
          · exact Or.inr h
        have : nilpotencyClass (x - z) - 1 ≤ (m - 1) + (n - 1) := by
          rcases hc with h | h
          · omega
          · have h0 : m = 0 := by omega
            have : (x - y) ^ 0 = 0 := h0 ▸ hm
            rw [pow_zero] at this
            have hs : ∀ t : R, t = 0 := fun t => by rw [← mul_one t, this, mul_zero]
            have : nilpotencyClass (x - z) = 0 := by
              have : (x - z) ^ 0 = 0 := hs _
              have := hle _ 0 this
              omega
            omega
        exact_mod_cast this
      · rw [hdeg_not _ hb]
        simp
    · rw [hdeg_not _ ha]
      simp
