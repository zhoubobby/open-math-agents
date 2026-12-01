import OMAStatements.S_mo_98876
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_98876.main := by
  intro t s k _ payoff
  let hist : (Fin t → ℕ) → ℕ → ℚ := fun x j => ∑ i, if x i = j then (1 : ℚ) else 0
  have hact : ∀ x : Fin t → ℕ, ((OMA.S_mo_98876.active x).card : ℚ) = (t : ℚ) - hist x 0 := by
    intro x
    have h1 : hist x 0 = ((Finset.univ.filter (fun i => ¬ 0 < x i)).card : ℚ) := by
      simp only [hist]
      rw [Finset.sum_boole]
      congr 2
      ext i; simp
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin t)))
      (p := fun i => 0 < x i)
    rw [Finset.card_univ, Fintype.card_fin] at h2
    rw [h1, OMA.S_mo_98876.active]
    have h3 : ((Finset.univ.filter (fun i => 0 < x i)).card : ℚ) +
        ((Finset.univ.filter (fun i => ¬ 0 < x i)).card : ℚ) = (t : ℚ) := by exact_mod_cast h2
    linarith
  have hupd : ∀ (x : Fin t → ℕ) (i : Fin t), 0 < x i →
      hist (Function.update x i (x i - 1)) = OMA.S_mo_98876.move (hist x) (x i) := by
    intro x i hi
    funext j
    simp only [hist, OMA.S_mo_98876.move]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : ∑ i' ∈ Finset.univ.erase i,
        (if Function.update x i (x i - 1) i' = j then (1 : ℚ) else 0) =
        ∑ i' ∈ Finset.univ.erase i, (if x i' = j then (1 : ℚ) else 0) := by
      apply Finset.sum_congr rfl
      intro i' hi'
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi')]
    rw [hrest, Function.update_self]
    by_cases ha : x i - 1 = j <;> by_cases hb : x i = j <;> simp [ha, hb] <;> ring
  have key : ∀ k (x : Fin t → ℕ), (∀ i, x i ≤ s) →
      OMA.S_mo_98876.labeled payoff k x = OMA.S_mo_98876.bySize t s payoff k (hist x) := by
    intro k
    induction k with
    | zero =>
      intro x _
      simp only [OMA.S_mo_98876.labeled, OMA.S_mo_98876.bySize]
      rw [hact x]
    | succ k ih =>
      intro x hx
      simp only [OMA.S_mo_98876.labeled, OMA.S_mo_98876.bySize]
      rw [hact x]
      congr 1
      have e1 : ∑ i ∈ OMA.S_mo_98876.active x,
          OMA.S_mo_98876.labeled payoff k (Function.update x i (x i - 1)) =
          ∑ i ∈ OMA.S_mo_98876.active x,
            OMA.S_mo_98876.bySize t s payoff k (OMA.S_mo_98876.move (hist x) (x i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' : 0 < x i := by simpa [OMA.S_mo_98876.active] using hi
        rw [ih, hupd x i hi']
        intro j
        by_cases hj : j = i
        · subst hj; rw [Function.update_self]; exact le_trans (Nat.sub_le _ _) (hx j)
        · rw [Function.update_of_ne hj]; exact hx j
      rw [e1, ← Finset.sum_fiberwise_of_maps_to (s := OMA.S_mo_98876.active x)
        (t := Finset.Icc 1 s) (g := x)]
      · apply Finset.sum_congr rfl
        intro r hr
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        simp only [hist, Finset.sum_mul, OMA.S_mo_98876.active, Finset.filter_filter]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : x i = r
        · subst h
          rw [if_pos ⟨by omega, rfl⟩, if_pos rfl, one_mul]
        · rw [if_neg (fun hh => h hh.2), if_neg h, zero_mul]
      · intro i hi
        have hi' : 0 < x i := by simpa [OMA.S_mo_98876.active] using hi
        exact Finset.mem_Icc.mpr ⟨hi', hx i⟩
  rw [key k _ (fun _ => le_refl s)]
  congr 1
  funext r
  simp only [hist]
  by_cases h : s = r
  · simp [h]
  · simp [h]
