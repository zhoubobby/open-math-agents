import OMAStatements.S_arxiv_2504_16716
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_16716.main := by
  intro n a hn hpos hsum hcop
  set l := Finset.univ.lcm a with hl
  have ha : ∀ i, a i ∣ l := fun i => Finset.dvd_lcm (Finset.mem_univ i)
  have hl0 : l ≠ 0 := by
    intro h
    rw [hl, Finset.lcm_eq_zero_iff] at h
    obtain ⟨i, _, hi⟩ := h
    exact absurd hi (hpos i).ne'
  have hlpos : 0 < l := Nat.pos_of_ne_zero hl0
  have hw1 : ∀ i, 1 ≤ l / a i := fun i =>
    Nat.div_pos (Nat.le_of_dvd hlpos (ha i)) (hpos i)
  have hwsum : ∑ i, l / a i = l := by
    have hq : ∑ i, ((l / a i : ℕ) : ℚ) = (l : ℚ) := by
      have : ∀ i, ((l / a i : ℕ) : ℚ) = (l : ℚ) * (1 / (a i : ℚ)) := by
        intro i
        rw [Nat.cast_div (ha i) (by exact_mod_cast (hpos i).ne')]
        ring
      simp only [this, ← Finset.mul_sum, hsum, mul_one]
    exact_mod_cast hq
  have hdisj : ∀ i j, i ≠ j → ∀ k, 0 < k → k < l → a i ∣ k → a j ∣ k → False := by
    intro i j hij k hk0 hkl hi hj
    have h1 : l ∣ k * (l / a i) := by
      obtain ⟨c, rfl⟩ := hi
      exact ⟨c, by rw [mul_comm (a i) c, mul_assoc, Nat.mul_div_cancel' (ha i), mul_comm]⟩
    have h2 : l ∣ k * (l / a j) := by
      obtain ⟨c, rfl⟩ := hj
      exact ⟨c, by rw [mul_comm (a j) c, mul_assoc, Nat.mul_div_cancel' (ha j), mul_comm]⟩
    have h3 : l ∣ Nat.gcd (k * (l / a i)) (k * (l / a j)) := Nat.dvd_gcd h1 h2
    rw [Nat.gcd_mul_left, hcop i j hij, mul_one] at h3
    exact absurd (Nat.le_of_dvd hk0 h3) (by omega)
  have hcard_i : ∀ i, ((Finset.Ioo 0 l).filter (fun k => a i ∣ k)).card = l / a i - 1 := by
    intro i
    have h := Nat.Ioc_filter_dvd_card_eq_div l (a i)
    rw [← Finset.Ioo_insert_right hlpos, Finset.filter_insert, if_pos (ha i),
      Finset.card_insert_of_notMem (by simp)] at h
    omega
  have hT : ((Finset.Ioo 0 l).filter (fun k => ¬ ∀ i, ¬ a i ∣ k)) =
      Finset.univ.biUnion (fun i => (Finset.Ioo 0 l).filter (fun k => a i ∣ k)) := by
    ext k; simp
  have hTcard : ((Finset.Ioo 0 l).filter (fun k => ¬ ∀ i, ¬ a i ∣ k)).card =
      ∑ i, (l / a i - 1) := by
    rw [hT, Finset.card_biUnion]
    · exact Finset.sum_congr rfl (fun i _ => hcard_i i)
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro k hki hkj
      simp only [Finset.mem_filter, Finset.mem_Ioo] at hki hkj
      exact hdisj i j hij k hki.1.1 hki.1.2 hki.2 hkj.2
  have htot := Finset.card_filter_add_card_filter_not
    (s := Finset.Ioo 0 l) (p := fun k => ∀ i, ¬ a i ∣ k)
  rw [hTcard, Nat.card_Ioo] at htot
  have hs1 : ∑ i, (l / a i - 1) + n = l := by
    have : ∑ i, (l / a i - 1) + ∑ _i : Fin n, 1 = ∑ i, l / a i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hw1 i))
    simpa [hwsum] using this
  omega
