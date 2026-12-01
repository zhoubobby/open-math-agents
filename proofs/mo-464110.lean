import OMAStatements.S_mo_464110
import Mathlib

open Matrix OMA.S_mo_464110 in
theorem OMA.solution : type_of% @OMA.S_mo_464110.main := by
  intro n m _ A B _ _ initial hinit
  have htr : ∀ s : Finset (Fin n), trace (A * selector s * B * selector s) = score A B s := by
    intro s
    simp only [trace, diag, selector, mul_diagonal]
    simp only [mul_apply, mul_diagonal, score]
    simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [diagonal_apply, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_one]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hmax : ∀ x y : ℝ, (x + y + |x - y|) / 2 = max x y := by
    intro x y
    rcases le_total x y with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_right h]; ring
    · rw [abs_of_nonneg (by linarith), max_eq_left h]; ring
  have hfold : ∀ (L : List ℝ) (x0 : ℝ),
      x0 ≤ L.foldl (fun x y => (x + y + |x - y|) / 2) x0 ∧
      (∀ y ∈ L, y ≤ L.foldl (fun x y => (x + y + |x - y|) / 2) x0) ∧
      (L.foldl (fun x y => (x + y + |x - y|) / 2) x0 = x0 ∨
        L.foldl (fun x y => (x + y + |x - y|) / 2) x0 ∈ L) := by
    intro L
    induction L with
    | nil => intro x0; simp
    | cons a L ih =>
      intro x0
      obtain ⟨h1, h2, h3⟩ := ih ((x0 + a + |x0 - a|) / 2)
      simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
      rw [hmax] at h1 h2 h3 ⊢
      refine ⟨(le_max_left _ _).trans h1, ⟨(le_max_right _ _).trans h1, h2⟩, ?_⟩
      rcases h3 with h | h
      · rw [h]
        rcases le_total x0 a with h' | h'
        · rw [max_eq_right h']; right; left; rfl
        · rw [max_eq_left h']; left; rfl
      · right; right; exact h
  obtain ⟨h1, h2, h3⟩ := hfold ((Finset.univ.powersetCard m : Finset (Finset (Fin n))).toList.map
    (score A B)) (score A B initial)
  refine ⟨?_, ?_⟩
  · rcases h3 with h | h
    · exact ⟨initial, hinit, by rw [htr]; exact h⟩
    · obtain ⟨s, hs, e⟩ := List.mem_map.mp h
      rw [Finset.mem_toList, Finset.mem_powersetCard] at hs
      exact ⟨s, hs.2, by rw [htr]; exact e.symm⟩
  · rintro r ⟨s, hs, rfl⟩
    rw [htr]
    apply h2
    apply List.mem_map.mpr
    exact ⟨s, by rw [Finset.mem_toList, Finset.mem_powersetCard]; exact ⟨Finset.subset_univ _, hs⟩,
      rfl⟩
