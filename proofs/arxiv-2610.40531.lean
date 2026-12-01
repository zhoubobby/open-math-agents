import OMAStatements.S_arxiv_2610_40531
import Mathlib

open OMA.S_arxiv_2610_40531 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_40531.main := by
  intro n K hn A D z
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hcard : ∀ i : Fin n, ((Finset.univ.erase i).card : ℝ) = (n : ℝ) - 1 := by
    intro i
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega)]
    simp
  set S : Fin n → ℝ := fun i => ∑ j ∈ Finset.univ.erase i, A i j with hS
  set c : Fin n → ℝ := fun i => (D i - S i) / ((n : ℝ) - 1) with hc
  have hcorr : ∀ i j, corr A D i j = if i = j then 0 else A i j + c i := fun i j => rfl
  have hsplit : ∀ (i : Fin n) (f : Fin n → ℝ), ∑ j, f j = f i + ∑ j ∈ Finset.univ.erase i, f j :=
    fun i f => (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have hrow : ∀ i, ∑ j, corr A D i j = D i := by
    intro i
    rw [hsplit i, hcorr, if_pos rfl, zero_add]
    rw [Finset.sum_congr rfl (fun j hj => by rw [hcorr, if_neg (Ne.symm (Finset.ne_of_mem_erase hj))])]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    show S i + ((n : ℝ) - 1) * ((D i - S i) / ((n : ℝ) - 1)) = D i
    field_simp
    ring
  have hfilt : ∀ (i : Fin n) (l : Fin K), Finset.univ.filter (fun j => j ≠ i ∧ z j = l) =
      (Finset.univ.erase i).filter (fun j => z j = l) := by
    intro i l; ext j; simp [and_comm]
  have hbc : ∀ i l, blockCount (corr A D) z i l =
      blockCount A z i l + ((Finset.univ.filter (fun j => j ≠ i ∧ z j = l)).card : ℝ) * c i := by
    intro i l
    unfold blockCount
    rw [Finset.sum_congr rfl (fun j hj => by
      rw [hcorr, if_neg (Ne.symm (Finset.mem_filter.mp hj).2.1)])]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  refine ⟨fun i => by rw [hcorr, if_pos rfl], hrow, ?_, ?_, ?_, ?_⟩
  · intro i l
    rw [hbc, add_sub_cancel_left]
    have hc2 : ((Finset.univ.filter (fun j => j ≠ i ∧ z j = l)).card : ℝ) =
        ((Finset.univ.filter (fun j => z j = l)).card : ℝ) - (if z i = l then 1 else 0) := by
      rw [hfilt]
      have : (Finset.univ.erase i).filter (fun j => z j = l) =
          (Finset.univ.filter (fun j => z j = l)).erase i := by
        ext j; simp [and_comm]
      rw [this]
      split_ifs with h
      · rw [Finset.card_erase_of_mem (by simp [h]), Nat.cast_sub]
        · simp
        · exact Finset.card_pos.mpr ⟨i, by simp [h]⟩
      · rw [Finset.erase_eq_of_notMem (by simp [h])]; simp
    rw [hc2]
    show _ * ((D i - S i) / ((n : ℝ) - 1)) = _
    ring
  · intro i
    have h := Finset.sum_fiberwise_of_maps_to (s := Finset.univ.erase i) (t := Finset.univ)
      (g := z) (fun _ _ => Finset.mem_univ _) (fun j => corr A D i j)
    unfold blockCount
    simp_rw [hfilt]
    rw [h, ← hrow i, hsplit i (corr A D i), hcorr, if_pos rfl, zero_add]
  · intro w i
    set W := ∑ j' ∈ Finset.univ.erase i, w j' with hW
    simp only [Matrix.mulVec, dotProduct]
    rw [hsplit i (fun j => corr A D i j * w j), hsplit i (fun j => A i j * (w j - W / ((n : ℝ) - 1))),
      hcorr, if_pos rfl, zero_mul, zero_add]
    rw [Finset.sum_congr rfl (fun j hj => by
      rw [hcorr, if_neg (Ne.symm (Finset.ne_of_mem_erase hj))])]
    have e1 : ∑ j ∈ Finset.univ.erase i, (A i j + c i) * w j =
        ∑ j ∈ Finset.univ.erase i, A i j * w j + c i * W := by
      rw [hW, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    have e2 : ∑ j ∈ Finset.univ.erase i, A i j * (w j - W / ((n : ℝ) - 1)) =
        ∑ j ∈ Finset.univ.erase i, A i j * w j - S i * (W / ((n : ℝ) - 1)) := by
      rw [hS, Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [e1, e2]
    show _ + (D i - S i) / ((n : ℝ) - 1) * W = _
    field_simp
    ring
  · intro i j
    have hR : A.mulVec (fun _ => 1) i = A i i + S i := by
      simp only [Matrix.mulVec, dotProduct, mul_one]
      exact hsplit i (fun j => A i j)
    rw [hR, hcorr]
    split_ifs with h
    · subst h
      field_simp
      ring
    · show A i j + (D i - S i) / ((n : ℝ) - 1) = _
      field_simp
      ring
