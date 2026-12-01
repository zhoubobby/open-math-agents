import OMAStatements.S_mo_251115
import Mathlib

open OMA.S_mo_251115 in
theorem OMA.solution : type_of% @OMA.S_mo_251115.main := by
  intro n x
  classical
  have hsingle : ∀ (i : Fin n) (y : Fin n → ℝ), ∑ k, (Pi.single i (1 : ℝ) : Fin n → ℝ) k * y k = y i := by
    intro i y
    simp [Pi.single_apply]
  have hsingle2 : ∀ i : Fin n, ∑ k, ((Pi.single i (1 : ℝ) : Fin n → ℝ) k) ^ 2 = 1 := by
    intro i
    simp [Pi.single_apply, ite_pow]
  have hfeas_single : ∀ i : Fin n, Feasible (Pi.single i 1) := by
    intro i
    refine ⟨fun k => ?_, hsingle2 i⟩
    by_cases h : k = i
    · subst h; simp
    · simp [h]
  -- positive case
  have pos : ∀ y : Fin n → ℝ, (∀ i, 0 < y i) → ∀ w, Feasible w →
      ((∀ v : Fin n → ℝ, Feasible v → obj y w ≤ obj y v) ↔ ∃ i, w = Pi.single i 1 ∧ ∀ j, |y i| ≤ |y j|) := by
    intro y hy w hw
    have hobj : ∀ v : Fin n → ℝ, Feasible v → obj y v = ∑ k, v k * y k := by
      intro v hv
      exact abs_of_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (hv.1 k) (hy k).le)
    have hle1 : ∀ v : Fin n → ℝ, Feasible v → ∀ k, v k ≤ 1 := by
      intro v hv k
      have h1 : v k ^ 2 ≤ ∑ j, v j ^ 2 :=
        Finset.single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ k)
      rw [hv.2] at h1
      nlinarith [hv.1 k]
    have hlow : ∀ v : Fin n → ℝ, Feasible v → ∀ i, (∀ j, y i ≤ y j) → y i ≤ obj y v := by
      intro v hv i hi
      rw [hobj v hv]
      calc y i = ∑ k, v k ^ 2 * y i := by rw [← Finset.sum_mul, hv.2, one_mul]
        _ ≤ ∑ k, v k * y k := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h1 := hle1 v hv k
          have h0 := hv.1 k
          have : v k ^ 2 ≤ v k := by nlinarith
          nlinarith [hi k, hy k, hy i, mul_le_mul_of_nonneg_right this (hy k).le]
    obtain ⟨i0, -, hi0⟩ : ∃ i0 ∈ (Finset.univ : Finset (Fin n)), ∀ j ∈ Finset.univ, y i0 ≤ y j := by
      apply Finset.exists_min_image
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at hne
      have := hw.2
      simp at this
    constructor
    · intro hopt
      have h1 := hopt _ (hfeas_single i0)
      rw [hobj _ (hfeas_single i0), hsingle, hobj w hw] at h1
      have h2 := hlow w hw i0 (fun j => hi0 j (Finset.mem_univ j))
      rw [hobj w hw] at h2
      -- termwise
      have hterm : ∀ k, (w k - w k ^ 2) * y k + w k ^ 2 * (y k - y i0) = 0 := by
        have hsum : ∑ k, ((w k - w k ^ 2) * y k + w k ^ 2 * (y k - y i0)) = 0 := by
          have e : ∑ k, ((w k - w k ^ 2) * y k + w k ^ 2 * (y k - y i0)) =
              ∑ k, w k * y k - (∑ k, w k ^ 2) * y i0 := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun k _ => by ring
          rw [e, hw.2]; linarith
        have hnn : ∀ k ∈ (Finset.univ : Finset (Fin n)),
            0 ≤ (w k - w k ^ 2) * y k + w k ^ 2 * (y k - y i0) := by
          intro k _
          have h1 := hle1 w hw k
          have h0 := hw.1 k
          have ha : 0 ≤ w k - w k ^ 2 := by nlinarith
          have hb := hi0 k (Finset.mem_univ k)
          exact add_nonneg (mul_nonneg ha (hy k).le) (mul_nonneg (sq_nonneg _) (by linarith))
        intro k
        exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum k (Finset.mem_univ k)
      have h01 : ∀ k, w k = 0 ∨ (w k = 1 ∧ y k = y i0) := by
        intro k
        have h1 := hle1 w hw k
        have h0 := hw.1 k
        have ha : 0 ≤ (w k - w k ^ 2) * y k := mul_nonneg (by nlinarith) (hy k).le
        have hb : 0 ≤ w k ^ 2 * (y k - y i0) :=
          mul_nonneg (sq_nonneg _) (by linarith [hi0 k (Finset.mem_univ k)])
        have ha0 : (w k - w k ^ 2) * y k = 0 := by linarith [hterm k]
        have hb0 : w k ^ 2 * (y k - y i0) = 0 := by linarith [hterm k]
        rcases mul_eq_zero.mp ha0 with h | h
        · have : w k = 0 ∨ w k = 1 := by
            have : w k * (1 - w k) = 0 := by linarith
            rcases mul_eq_zero.mp this with h' | h'
            · left; exact h'
            · right; linarith
          rcases this with h' | h'
          · left; exact h'
          · right; refine ⟨h', ?_⟩
            rw [h'] at hb0; linarith
        · exact absurd h (hy k).ne'
      obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
        by_contra hall
        push Not at hall
        have := hw.2
        simp [hall] at this
      have hwi : w i = 1 ∧ y i = y i0 := (h01 i).resolve_left hi
      refine ⟨i, ?_, fun j => ?_⟩
      · funext k
        by_cases hk : k = i
        · subst hk; simp [hwi.1]
        · rw [Pi.single_eq_of_ne hk]
          rcases h01 k with h | h
          · exact h
          · exfalso
            have hs : w i ^ 2 + w k ^ 2 ≤ ∑ j, w j ^ 2 := by
              have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => w j ^ 2)
                (Finset.subset_univ {i, k}) (fun j _ _ => sq_nonneg _)
              rwa [Finset.sum_pair (Ne.symm hk)] at this
            rw [hw.2, hwi.1, h.1] at hs
            norm_num at hs
      · rw [abs_of_pos (hy i), abs_of_pos (hy j), hwi.2]
        exact hi0 j (Finset.mem_univ j)
    · rintro ⟨i, rfl, hi⟩ v hv
      rw [hobj _ (hfeas_single i), hsingle]
      exact hlow v hv i (fun j => by
        have := hi j; rwa [abs_of_pos (hy i), abs_of_pos (hy j)] at this)
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi⟩ ⟨j, hj⟩
    refine ⟨?_, fun r ⟨w, _, hr⟩ => hr ▸ abs_nonneg _⟩
    by_cases hi0 : x i = 0
    · exact ⟨Pi.single i 1, hfeas_single i, by simp [obj, hsingle, hi0]⟩
    by_cases hj0 : x j = 0
    · exact ⟨Pi.single j 1, hfeas_single j, by simp [obj, hsingle, hj0]⟩
    have hilt : x i < 0 := lt_of_le_of_ne hi hi0
    have hjgt : 0 < x j := lt_of_le_of_ne hj (Ne.symm hj0)
    have hij : i ≠ j := by intro h; subst h; linarith
    set s := Real.sqrt (x i ^ 2 + x j ^ 2) with hs
    have hspos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hs2 : s ^ 2 = x i ^ 2 + x j ^ 2 := Real.sq_sqrt (by positivity)
    let w : Fin n → ℝ := fun k => (x j / s) * (Pi.single i (1 : ℝ) : Fin n → ℝ) k + (-x i / s) * (Pi.single j (1 : ℝ) : Fin n → ℝ) k
    have hwx : ∑ k, w k * x k = 0 := by
      simp only [w, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hsingle]
      ring
    have hw2 : ∑ k, w k ^ 2 = 1 := by
      have e : ∀ k, w k ^ 2 = (x j / s) ^ 2 * ((Pi.single i (1 : ℝ) : Fin n → ℝ) k) ^ 2 +
          (-x i / s) ^ 2 * ((Pi.single j (1 : ℝ) : Fin n → ℝ) k) ^ 2 := by
        intro k
        simp only [w]
        by_cases hki : k = i
        · subst hki; simp [Pi.single_eq_of_ne hij]
        · by_cases hkj : k = j
          · subst hkj; simp [Pi.single_eq_of_ne hki]
          · simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
      simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hsingle2]
      field_simp
      linarith [hs2]
    refine ⟨w, ⟨fun k => ?_, hw2⟩, by simp [obj, hwx]⟩
    simp only [w]
    have a1 : 0 ≤ x j / s := div_nonneg hjgt.le hspos.le
    have a2 : 0 ≤ -x i / s := div_nonneg (by linarith) hspos.le
    have b1 : 0 ≤ (Pi.single i (1 : ℝ) : Fin n → ℝ) k := by
      by_cases h : k = i
      · subst h; simp
      · simp [h]
    have b2 : 0 ≤ (Pi.single j (1 : ℝ) : Fin n → ℝ) k := by
      by_cases h : k = j
      · subst h; simp
      · simp [h]
    positivity
  · rintro (hpos | hneg) w hw
    · exact pos x hpos w hw
    · have := pos (fun k => -x k) (fun k => by linarith [hneg k]) w hw
      have hobj : ∀ v : Fin n → ℝ, obj (fun k => -x k) v = obj x v := by
        intro v
        simp only [obj, mul_neg, Finset.sum_neg_distrib, abs_neg]
      simp only [hobj, abs_neg] at this
      exact this
