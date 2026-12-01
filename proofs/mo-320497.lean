import OMAStatements.S_mo_320497
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_320497.main := by
  intro n k x
  classical
  have hz : ∀ a b : ZMod 2, a ≠ b ↔ b = a + 1 := by decide
  let e : (Fin n → ZMod 2) ≃ Finset (Fin n) :=
    { toFun := fun y => Finset.univ.filter (fun i => x i ≠ y i)
      invFun := fun S i => if i ∈ S then x i + 1 else x i
      left_inv := fun y => by
        funext i
        by_cases h : x i = y i
        · simp [h]
        · simp [h, (hz _ _).mp h]
      right_inv := fun S => by
        ext i
        by_cases h : i ∈ S
        · simp [h]
        · simp [h] }
  have hd : ∀ y, hammingDist x y = (e y).card := fun y => rfl
  have h1 : (Finset.univ.filter fun y : Fin n → ZMod 2 => hammingDist x y ≤ k).card =
      ((Finset.univ : Finset (Finset (Fin n))).filter fun S => S.card ≤ k).card := by
    apply Finset.card_bij (fun y _ => e y)
    · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; rwa [← hd]
    · intro a _ b _ h; exact e.injective h
    · intro S hS
      refine ⟨e.symm S, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      rw [hd, Equiv.apply_symm_apply]; exact hS
  rw [h1, Finset.card_eq_sum_card_fiberwise (f := fun S : Finset (Fin n) => S.card)
    (t := Finset.range (k + 1))]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have hset : ((Finset.univ : Finset (Finset (Fin n))).filter fun S => S.card ≤ k).filter
        (fun S => S.card = i) = Finset.powersetCard i Finset.univ := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      omega
    rw [hset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro S hS
    have := (Finset.mem_filter.mp hS).2
    show S.card ∈ (Finset.range (k + 1) : Set ℕ)
    rw [Finset.coe_range, Set.mem_Iio]; omega
