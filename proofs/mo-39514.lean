import OMAStatements.S_mo_39514
import Mathlib

open OMA.S_mo_39514

theorem OMA.solution : type_of% @OMA.S_mo_39514.main := by
  intro n A ω hA
  have hP : ∏ i, A i i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hA i
  have hlow : (Dm A - ω • Em A).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    simp only [Dm, Em, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      Matrix.of_apply]
    rw [if_neg (ne_of_lt hij'), if_neg (not_lt.mpr hij'.le)]
    simp
  have hup : ((1 - ω) • Dm A + ω • Fm A).IsUpperTriangular := by
    intro i j hij
    have hij' : j < i := hij
    simp only [Dm, Fm, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      Matrix.of_apply]
    rw [if_neg (ne_of_gt hij'), if_neg (not_lt.mpr hij'.le)]
    simp
  have d1 : (Dm A - ω • Em A).det = ∏ i, A i i := by
    rw [Matrix.det_of_isLowerTriangular _ hlow]
    apply Finset.prod_congr rfl
    intro i _
    simp [Dm, Em]
  have d2 : ((1 - ω) • Dm A + ω • Fm A).det = (1 - ω) ^ n * ∏ i, A i i := by
    rw [Matrix.det_of_isUpperTriangular hup]
    simp [Dm, Fm, Finset.prod_mul_distrib]
  have part1 : (Lrel ω A).det = (1 - ω) ^ n := by
    rw [Lrel, Matrix.det_mul, Matrix.det_nonsing_inv, d1, d2, Ring.inverse_eq_inv']
    field_simp
  refine ⟨part1, fun hn hroots => ?_⟩
  have hdet := Matrix.det_eq_prod_roots_charpoly (Lrel ω A)
  rw [part1] at hdet
  set s := (Lrel ω A).charpoly.roots with hs
  have hcard : s.card = n := by
    rw [hs, IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  have hne : s ≠ 0 := by
    intro h; rw [h] at hcard; simp at hcard; omega
  have key : ∀ t : Multiset ℝ, (∀ x ∈ t, 0 ≤ x ∧ x < 1) → t ≠ 0 → t.prod < 1 := by
    intro t
    induction t using Multiset.induction_on with
    | empty => intro _ h; exact absurd rfl h
    | cons a t ih =>
      intro h _
      rw [Multiset.prod_cons]
      have ha := h a (Multiset.mem_cons_self a t)
      by_cases ht : t = 0
      · rw [ht, Multiset.prod_zero, mul_one]; exact ha.2
      · have h1 := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx)) ht
        have h2 : 0 ≤ t.prod := Multiset.prod_nonneg fun x hx => (h x (Multiset.mem_cons_of_mem hx)).1
        nlinarith
  have hnorm : ‖s.prod‖ = (s.map fun z => ‖z‖).prod := by
    have := map_multiset_prod (normHom : ℂ →*₀ ℝ) s
    simpa using this
  have hlt : ‖s.prod‖ < 1 := by
    rw [hnorm]
    apply key
    · intro x hx
      rw [Multiset.mem_map] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      exact ⟨norm_nonneg _, hroots z hz⟩
    · simpa using hne
  rw [← hdet, norm_pow] at hlt
  rw [norm_sub_rev]
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (by omega)).mp hlt
