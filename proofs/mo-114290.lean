import OMAStatements.S_mo_114290
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_114290.main := by
  intro r hr
  classical
  have hN : (0 : ℤ) < 3 * (r : ℤ) := by positivity
  refine ⟨{n : ℤ | n % (3 * (r : ℤ)) < 2 * r}, fun m => ?_, fun n => ?_⟩
  · -- the residue map is a bijection from the window onto [0, 3r)
    have hcard : ((Finset.Ico m (m + 3 * (r : ℤ))).filter
        (· ∈ {n : ℤ | n % (3 * (r : ℤ)) < 2 * r})).card =
        ((Finset.Ico (0 : ℤ) (3 * r)).filter (fun y => y < 2 * (r : ℤ))).card := by
      apply Finset.card_bij (fun n _ => n % (3 * (r : ℤ)))
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hn ⊢
        exact ⟨⟨Int.emod_nonneg _ hN.ne', Int.emod_lt_of_pos _ hN⟩, hn.2⟩
      · intro a ha b hb hab
        simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb
        have h1 := Int.emod_add_mul_ediv a (3 * r)
        have h2 := Int.emod_add_mul_ediv b (3 * r)
        have hq : a / (3 * r) = b / (3 * r) := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with h | h
          · have : a / (3 * r) + 1 ≤ b / (3 * r) := h
            nlinarith
          · have : b / (3 * r) + 1 ≤ a / (3 * r) := h
            nlinarith
        rw [hq] at h1; linarith
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_Ico] at hy
        refine ⟨m + (y - m) % (3 * r), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_Ico, Set.mem_ofPred_eq]
          have e : (m + (y - m) % (3 * r)) % (3 * r) = y := by
            rw [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.add_emod,
              add_sub_cancel, Int.emod_eq_of_lt hy.1.1 hy.1.2]
          refine ⟨⟨by linarith [Int.emod_nonneg (y - m) hN.ne'],
            by linarith [Int.emod_lt_of_pos (y - m) hN]⟩, ?_⟩
          rw [e]; exact hy.2
        · rw [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.add_emod,
            add_sub_cancel, Int.emod_eq_of_lt hy.1.1 hy.1.2]
    have : (Finset.Ico (0 : ℤ) (3 * r)).filter (fun y => y < 2 * (r : ℤ)) =
        Finset.Ico 0 (2 * (r : ℤ)) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    rw [this, Int.card_Ico] at hcard
    convert hcard using 3
    omega
  · rintro ⟨h1, h2, h3⟩
    simp only [Set.mem_ofPred_eq] at h1 h2 h3
    set x := n % (3 * (r : ℤ)) with hx
    have hx0 : 0 ≤ x := Int.emod_nonneg _ hN.ne'
    rw [Int.add_emod, ← hx] at h2 h3
    have hr0 : (0 : ℤ) ≤ (r : ℤ) % (3 * r) := Int.emod_nonneg _ hN.ne'
    rcases lt_or_ge x r with hxr | hxr
    · rw [show (2 * (r : ℤ)) % (3 * r) = 2 * r from Int.emod_eq_of_lt (by omega) (by omega),
        Int.emod_eq_of_lt (by omega) (by omega)] at h3
      omega
    · rw [show (r : ℤ) % (3 * r) = r from Int.emod_eq_of_lt (by omega) (by omega),
        Int.emod_eq_of_lt (by omega) (by omega)] at h2
      omega
