import OMAStatements.S_mo_481509
import Mathlib

/-- Positions `x i = i` on the line. One mass coordinate per ordered pair `(a, b)`: point `a` has mass `1` there and
point `b` has mass `W a b / (2 (a - b)^2)`, so two different points share exactly the coordinates `(i, j)` and `(j, i)`. -/
theorem OMA.solution : type_of% @OMA.S_mo_481509.main := by
  intro n W hsym hdiag
  let c : Fin n → Fin n → ℝ := fun a b => W a b / (2 * (((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)) ^ 2)
  let M : Fin n → Fin n × Fin n → ℝ := fun i p => if i = p.1 then 1 else if i = p.2 then c p.1 p.2 else 0
  refine ⟨n * n, 1, fun i k => M i (finProdFinEquiv.symm k), fun i _ => ((i : ℕ) : ℝ), ?_⟩
  intro i j
  show W i j = (∑ k : Fin (n * n), M i (finProdFinEquiv.symm k) * M j (finProdFinEquiv.symm k)) *
    (∑ _k : Fin 1, (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2)
  have hsum : (∑ k : Fin (n * n), M i (finProdFinEquiv.symm k) * M j (finProdFinEquiv.symm k)) =
      ∑ a : Fin n, ∑ b : Fin n, M i (a, b) * M j (a, b) :=
    (Equiv.sum_comp finProdFinEquiv.symm (fun p => M i p * M j p)).trans (Fintype.sum_prod_type _)
  rw [hsum, Fin.sum_univ_one]
  by_cases hij : i = j
  · subst hij
    simp [hdiag]
  · have hji : j ≠ i := Ne.symm hij
    have hd : (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ≠ 0 := by
      intro h
      apply hij
      have h1 : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by linarith
      exact Fin.ext (by exact_mod_cast h1)
    have hF : ∑ a : Fin n, ∑ b : Fin n, M i (a, b) * M j (a, b) = c i j + c j i := by
      rw [Finset.sum_eq_add i j hij]
      · congr 1
        · simp [M, hji]
        · simp [M, hij]
      · rintro a - ⟨hai, haj⟩
        apply Finset.sum_eq_zero
        intro b _
        simp only [M]
        rw [if_neg (Ne.symm hai), if_neg (Ne.symm haj)]
        by_cases hib : i = b
        · rw [if_pos hib, if_neg (fun h => hij (hib.trans h.symm))]
          simp
        · rw [if_neg hib]
          simp
      · intro h
        exact absurd (Finset.mem_univ i) h
      · intro h
        exact absurd (Finset.mem_univ j) h
    rw [hF]
    simp only [c]
    rw [hsym j i]
    have hd' : (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) ^ 2 = (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2 := by ring
    rw [hd']
    first
      | (field_simp; ring)
      | field_simp
