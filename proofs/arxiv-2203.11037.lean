import OMAStatements.S_arxiv_2203_11037
import Mathlib

open OMA.S_arxiv_2203_11037 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_11037.main := by
  intro w Z hw hZ11 hzero hrec
  have hpos : ∀ n m, 1 ≤ m → m ≤ n → 0 < Z n m := by
    intro n
    induction n with
    | zero => intro m h1 h2; omega
    | succ n ihn =>
      intro m
      induction m with
      | zero => intro h; omega
      | succ m ihm =>
        intro h1 h2
        by_cases h11 : n = 0 ∧ m = 0
        · obtain ⟨rfl, rfl⟩ := h11
          exact hZ11
        · rw [hrec (n + 1) (m + 1) h1 h2 (by
            intro h; simp only [Prod.mk.injEq] at h; omega)]
          simp only [Nat.add_sub_cancel]
          apply mul_pos (hw _ _)
          rcases le_or_gt (m + 1) n with h | h
          · have a := ihn (m + 1) (by omega) h
            have b : 0 ≤ Z (n + 1) m := by
              by_cases hm : 1 ≤ m
              · exact (ihm hm (by omega)).le
              · rw [hzero _ _ (by omega)]
            linarith
          · have hm : 1 ≤ m := by omega
            have a := ihm hm (by omega)
            have b : Z n (m + 1) = 0 := hzero _ _ (by omega)
            linarith
  refine ⟨hpos, ?_, ?_⟩
  · intro n m h2 hlt
    have hr := hrec n m (by omega) hlt.le (by intro h; simp only [Prod.mk.injEq] at h; omega)
    have p1 := hpos (n - 1) m (by omega) (by omega)
    have p2 := hpos n (m - 1) (by omega) (by omega)
    have p3 := hpos (n - 1) (m - 1) (by omega) (by omega)
    simp only [U, V]
    rw [hr]
    constructor
    · field_simp
    · field_simp
      ring
  · -- first column
    have hcol1 : ∀ k, Z (k + 2) 1 = Z 2 1 * ∏ i ∈ Finset.Icc 3 (k + 2), w i 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [hrec (k + 1 + 2) 1 (le_refl _) (by omega) (by
          intro h; simp only [Prod.mk.injEq] at h; omega)]
        rw [show k + 1 + 2 = (k + 2) + 1 by ring, Finset.prod_Icc_succ_top (by omega)]
        simp only [Nat.add_sub_cancel, Nat.sub_self]
        rw [hzero ((k + 2) + 1) 0 (by omega), ih]
        ring
    have h22 : Z 2 2 = w 2 2 * Z 2 1 := by
      rw [hrec 2 2 (by norm_num) le_rfl (by simp)]
      simp only [show (2 : ℕ) - 1 = 1 from rfl]
      rw [hzero 1 2 (by omega)]
      ring
    have hcol2 : ∀ k, Z (k + 2) 2 = Z 2 1 * ∑ l ∈ Finset.Icc 2 (k + 2),
        (∏ i ∈ Finset.Icc 3 l, w i 1) * ∏ j ∈ Finset.Icc l (k + 2), w j 2 := by
      intro k
      induction k with
      | zero =>
        rw [h22]; simp
        ring
      | succ k ih =>
        rw [hrec (k + 1 + 2) 2 (by norm_num) (by omega) (by
          intro h; simp only [Prod.mk.injEq] at h; omega)]
        rw [show k + 1 + 2 = (k + 2) + 1 by ring]
        simp only [Nat.add_sub_cancel, show (2 : ℕ) - 1 = 1 from rfl]
        rw [ih, hcol1 (k + 1), show k + 1 + 2 = (k + 2) + 1 by ring,
          Finset.sum_Icc_succ_top (a := 2) (b := k + 2) (by omega)]
        have hsplit : ∀ l ∈ Finset.Icc 2 (k + 2),
            (∏ i ∈ Finset.Icc 3 l, w i 1) * ∏ j ∈ Finset.Icc l ((k + 2) + 1), w j 2 =
            ((∏ i ∈ Finset.Icc 3 l, w i 1) * ∏ j ∈ Finset.Icc l (k + 2), w j 2) *
              w ((k + 2) + 1) 2 := by
          intro l hl
          rw [Finset.mem_Icc] at hl
          rw [Finset.prod_Icc_succ_top (by omega)]
          ring
        rw [Finset.sum_congr rfl hsplit, ← Finset.sum_mul]
        simp
        ring
    intro k
    rw [show 2 + k = k + 2 by ring, hcol2 k, h22]
    have p21 := hpos 2 1 (by norm_num) (by norm_num)
    have p22 := hw 2 2
    field_simp
