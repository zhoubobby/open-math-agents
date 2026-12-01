import OMAStatements.S_arxiv_2503_13191
import Mathlib

open OMA.S_arxiv_2503_13191 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2503_13191.main := by
  intro E _ _ d β s f
  set H : (E → Bool) → ℝ := fun x => ∑ i, β i * s x i with hH
  set Z : ℝ := ∑ y : E → Bool, Real.exp (H y) with hZ
  have hZpos : 0 < Z := Finset.sum_pos (fun y _ => Real.exp_pos _) Finset.univ_nonempty
  have hp : ∀ x, ergmDensity β s x = Real.exp (H x) / Z := fun x => rfl
  -- reduce to one coordinate
  have hone : ∀ m : E, ∑ x : E → Bool, ergmDensity β s x *
      (sigmoid (∑ i, β i * (s (Function.update x m true) i - s (Function.update x m false) i)) *
        (f (Function.update x m true) - f (Function.update x m false)) +
        f (Function.update x m false) - f x) = 0 := by
    intro m
    let up : (E → Bool) → (E → Bool) := fun x => Function.update x m true
    let dn : (E → Bool) → (E → Bool) := fun x => Function.update x m false
    let fl : (E → Bool) → (E → Bool) := fun x => Function.update x m (!x m)
    have hfl_inv : Function.Involutive fl := by
      intro x; funext a
      by_cases ha : a = m
      · subst ha; simp [fl]
      · simp [fl, Function.update_of_ne ha]
    have hup : ∀ x, up (fl x) = up x := fun x => by simp [up, fl]
    have hdn : ∀ x, dn (fl x) = dn x := fun x => by simp [dn, fl]
    have hflm : ∀ x, fl x m = !x m := fun x => by simp [fl]
    have hxup : ∀ x, x m = true → x = up x := fun x h => by
      funext a
      by_cases ha : a = m
      · subst ha; simp [up, h]
      · simp [up, Function.update_of_ne ha]
    have hxdn : ∀ x, x m = false → x = dn x := fun x h => by
      funext a
      by_cases ha : a = m
      · subst ha; simp [dn, h]
      · simp [dn, Function.update_of_ne ha]
    -- moving the false half to the true half
    have hsw : ∀ G : (E → Bool) → ℝ, (∀ x, G (fl x) = G x) →
        ∑ x, (if x m = true then 0 else G x) = ∑ x, (if x m = true then G x else 0) := by
      intro G hG
      calc ∑ x, (if x m = true then 0 else G x)
          = ∑ x, (if (fl x) m = true then 0 else G (fl x)) :=
            (Equiv.sum_comp (hfl_inv.toPerm fl) (fun x => if x m = true then 0 else G x)).symm
        _ = ∑ x, (if x m = true then G x else 0) := by
            apply Finset.sum_congr rfl
            intro x _
            rw [hflm, hG]
            cases x m <;> simp
    set B : (E → Bool) → ℝ := fun x =>
      sigmoid (∑ i, β i * (s (up x) i - s (dn x) i)) * (f (up x) - f (dn x)) + f (dn x) with hB
    have hsplit : ∀ F : (E → Bool) → ℝ, ∑ x, F x =
        ∑ x, (if x m = true then F x else 0) + ∑ x, (if x m = true then 0 else F x) := by
      intro F; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro x _; split_ifs <;> simp
    have h1 : ∑ x : E → Bool, ergmDensity β s x * B x =
        ∑ x, (if x m = true then (ergmDensity β s (up x) + ergmDensity β s (dn x)) * B x else 0) := by
      rw [hsplit]
      have e1 : ∑ x : E → Bool, (if x m = true then 0 else ergmDensity β s x * B x) =
          ∑ x : E → Bool, (if x m = true then 0 else ergmDensity β s (dn x) * B x) := by
        apply Finset.sum_congr rfl; intro x _
        split_ifs with h
        · rfl
        · rw [← hxdn x (by simpa using h)]
      rw [e1, hsw (fun x => ergmDensity β s (dn x) * B x) (fun x => by simp only [hB, hup, hdn]),
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro x _
      split_ifs with h
      · rw [← hxup x h]; ring
      · simp
    have h2 : ∑ x : E → Bool, ergmDensity β s x * f x =
        ∑ x, (if x m = true then ergmDensity β s (up x) * f (up x) +
          ergmDensity β s (dn x) * f (dn x) else 0) := by
      rw [hsplit]
      have e1 : ∑ x : E → Bool, (if x m = true then 0 else ergmDensity β s x * f x) =
          ∑ x : E → Bool, (if x m = true then 0 else ergmDensity β s (dn x) * f (dn x)) := by
        apply Finset.sum_congr rfl; intro x _
        split_ifs with h
        · rfl
        · rw [← hxdn x (by simpa using h)]
      rw [e1, hsw (fun x => ergmDensity β s (dn x) * f (dn x)) (fun x => by simp only [hdn]),
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro x _
      split_ifs with h
      · rw [← hxup x h]
      · simp
    have hpt : ∀ x, (ergmDensity β s (up x) + ergmDensity β s (dn x)) * B x =
        ergmDensity β s (up x) * f (up x) + ergmDensity β s (dn x) * f (dn x) := by
      intro x
      rw [hp, hp]
      simp only [hB, sigmoid]
      have hsum : ∑ i, β i * (s (up x) i - s (dn x) i) = H (up x) - H (dn x) := by
        simp only [hH, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hsum, neg_sub, Real.exp_sub]
      have h1 := Real.exp_pos (H (up x))
      have h2 := Real.exp_pos (H (dn x))
      field_simp
      ring
    have hfin : ∑ x : E → Bool, ergmDensity β s x *
        (sigmoid (∑ i, β i * (s (Function.update x m true) i - s (Function.update x m false) i)) *
          (f (Function.update x m true) - f (Function.update x m false)) +
          f (Function.update x m false) - f x) =
        ∑ x : E → Bool, ergmDensity β s x * B x - ∑ x : E → Bool, ergmDensity β s x * f x := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro x _
      simp only [hB, up, dn]; ring
    rw [hfin, h1, h2, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero; intro x _
    split_ifs
    · rw [hpt]; ring
    · ring
  unfold steinOp
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro m _
  have := hone m
  rw [← this]
