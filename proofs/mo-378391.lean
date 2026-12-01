import OMAStatements.S_mo_378391
import Mathlib

/-- The unit square. Any set of at most 5 pairs misses one pair `{a, b}`; reflecting `a` in the line through the other
two corners keeps the five remaining distances and changes the distance from `a` to `b`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378391.main) := by
  intro h
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℝ → EuclideanSpace ℝ (Fin 2),
      ∀ x y u v : ℝ, dist (P x y) (P u v) = Real.sqrt ((x - u) ^ 2 + (y - v) ^ 2) :=
    ⟨fun x y => !₂[x, y], by
      intro x y u v
      simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]⟩
  obtain ⟨p, hp0, hp1, hp2, hp3⟩ : ∃ p : Fin 4 → EuclideanSpace ℝ (Fin 2),
      p 0 = P 0 0 ∧ p 1 = P 1 0 ∧ p 2 = P 0 1 ∧ p 3 = P 1 1 :=
    ⟨![P 0 0, P 1 0, P 0 1, P 1 1], rfl, rfl, rfl, rfl⟩
  obtain ⟨S, hS, hcard, hrig⟩ := h 4 (by norm_num) p
  have hall : ∀ e : Fin 4 × Fin 4, e.1 < e.2 →
      e ∈ ({(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4)) := by decide
  have hmiss : (0, 1) ∉ S ∨ (0, 2) ∉ S ∨ (0, 3) ∉ S ∨ (1, 2) ∉ S ∨ (1, 3) ∉ S ∨ (2, 3) ∉ S := by
    by_contra hcon
    simp only [not_or, not_not] at hcon
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hcon
    have hsub : ({(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4)) ⊆ S := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    have h6' : ({(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4)).card = 6 := by decide
    omega
  have key : ∀ (a b : Fin 4) (N : EuclideanSpace ℝ (Fin 2)), a ≠ b → (a, b) ∉ S →
      (∀ e ∈ ({(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4)), e ≠ (a, b) →
        dist (Function.update p a N e.1) (Function.update p a N e.2) = dist (p e.1) (p e.2)) →
      dist N (p b) ≠ dist (p a) (p b) → False := by
    intro a b N hab hmem hpres hne
    have h1 := hrig (Function.update p a N)
      (fun e he => hpres e (hall e (hS e he)) (fun heq => hmem (by rw [← heq]; exact he))) a b
    rw [Function.update_self, Function.update_of_ne (Ne.symm hab)] at h1
    exact hne h1
  have fin : ∀ x y u v x' y' : ℝ, (x - u) ^ 2 + (y - v) ^ 2 ≠ (x' - u) ^ 2 + (y' - v) ^ 2 →
      dist (P x y) (P u v) ≠ dist (P x' y') (P u v) := by
    intro x y u v x' y' hne
    rw [hP, hP, ne_eq, Real.sqrt_inj (by positivity) (by positivity)]
    exact hne
  have d01 : (0 : Fin 4) ≠ 1 := by decide
  have d02 : (0 : Fin 4) ≠ 2 := by decide
  have d03 : (0 : Fin 4) ≠ 3 := by decide
  have d10 : (1 : Fin 4) ≠ 0 := by decide
  have d12 : (1 : Fin 4) ≠ 2 := by decide
  have d13 : (1 : Fin 4) ≠ 3 := by decide
  have d20 : (2 : Fin 4) ≠ 0 := by decide
  have d21 : (2 : Fin 4) ≠ 1 := by decide
  have d23 : (2 : Fin 4) ≠ 3 := by decide
  have d30 : (3 : Fin 4) ≠ 0 := by decide
  have d31 : (3 : Fin 4) ≠ 1 := by decide
  have d32 : (3 : Fin 4) ≠ 2 := by decide
  rcases hmiss with hm | hm | hm | hm | hm | hm
  · refine key 0 1 (P 0 2) (by decide) hm ?_ (by rw [hp1, hp0]; exact fin _ _ _ _ _ _ (by norm_num))
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hne <;>
      first
        | exact absurd rfl hne
        | norm_num [Function.update_apply, hp0, hp1, hp2, hp3, hP, d01, d02, d03, d10, d12, d13, d20, d21, d23, d30, d31, d32]
  · refine key 0 2 (P 2 0) (by decide) hm ?_ (by rw [hp2, hp0]; exact fin _ _ _ _ _ _ (by norm_num))
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hne <;>
      first
        | exact absurd rfl hne
        | norm_num [Function.update_apply, hp0, hp1, hp2, hp3, hP, d01, d02, d03, d10, d12, d13, d20, d21, d23, d30, d31, d32]
  · refine key 0 3 (P 1 1) (by decide) hm ?_ (by rw [hp3, hp0]; exact fin _ _ _ _ _ _ (by norm_num))
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hne <;>
      first
        | exact absurd rfl hne
        | norm_num [Function.update_apply, hp0, hp1, hp2, hp3, hP, d01, d02, d03, d10, d12, d13, d20, d21, d23, d30, d31, d32]
  · refine key 1 2 (P 0 1) (by decide) hm ?_ (by rw [hp2, hp1]; exact fin _ _ _ _ _ _ (by norm_num))
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hne <;>
      first
        | exact absurd rfl hne
        | norm_num [Function.update_apply, hp0, hp1, hp2, hp3, hP, d01, d02, d03, d10, d12, d13, d20, d21, d23, d30, d31, d32]
  · refine key 1 3 (P (-1) 0) (by decide) hm ?_ (by rw [hp3, hp1]; exact fin _ _ _ _ _ _ (by norm_num))
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hne <;>
      first
        | exact absurd rfl hne
        | norm_num [Function.update_apply, hp0, hp1, hp2, hp3, hP, d01, d02, d03, d10, d12, d13, d20, d21, d23, d30, d31, d32]
  · refine key 2 3 (P 0 (-1)) (by decide) hm ?_ (by rw [hp3, hp2]; exact fin _ _ _ _ _ _ (by norm_num))
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hne <;>
      first
        | exact absurd rfl hne
        | norm_num [Function.update_apply, hp0, hp1, hp2, hp3, hP, d01, d02, d03, d10, d12, d13, d20, d21, d23, d30, d31, d32]
