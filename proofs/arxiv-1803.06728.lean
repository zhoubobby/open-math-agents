import OMAStatements.S_arxiv_1803_06728
import Mathlib

open OMA.S_arxiv_1803_06728 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1803_06728.main := by
  intro n ω hstep_ hinj ⟨i, hi, hiq⟩ ⟨j, hj, hjq⟩
  have key1 : ∀ p z : ℤ × ℤ, (hstep z = hstep p ∨ vstep z = hstep p) →
      z = p ∨ z = (p.1 + hdir p.2, p.2 + vdir p.1) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [hstep, vstep, hdir, vdir, Prod.mk.injEq] at h ⊢
    split_ifs at * <;> omega
  have key2 : ∀ p z : ℤ × ℤ, (hstep z = vstep p ∨ vstep z = vstep p) →
      z = p ∨ z = (p.1 + hdir p.2, p.2 + vdir p.1) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [hstep, vstep, hdir, vdir, Prod.mk.injEq] at h ⊢
    split_ifs at * <;> omega
  have hne : ∀ p : ℤ × ℤ, hstep p ≠ vstep p := by
    rintro ⟨a, b⟩ h
    simp only [hstep, vstep, hdir, Prod.mk.injEq] at h
    split_ifs at h <;> omega
  have dh : ∀ p : ℤ × ℤ, |p.1 - (hstep p).1| + |p.2 - (hstep p).2| = 1 := by
    rintro ⟨a, b⟩
    simp only [hstep, hdir]
    split_ifs <;> norm_num
  have dv : ∀ p : ℤ × ℤ, |p.1 - (vstep p).1| + |p.2 - (vstep p).2| = 1 := by
    rintro ⟨a, b⟩
    simp only [vstep, vdir]
    split_ifs <;> norm_num
  rcases i with _ | i
  · exact ⟨Or.inl hiq.symm, by rw [hiq]; exact dh _⟩
  rcases j with _ | j
  · exact ⟨Or.inr hjq.symm, by rw [hjq]; exact dv _⟩
  exfalso
  have hi' := key1 (ω n) (ω i) (by
    rcases hstep_ i (by omega) with h | h
    · exact Or.inl (h.symm.trans hiq)
    · exact Or.inr (h.symm.trans hiq))
  have hj' := key2 (ω n) (ω j) (by
    rcases hstep_ j (by omega) with h | h
    · exact Or.inl (h.symm.trans hjq)
    · exact Or.inr (h.symm.trans hjq))
  rcases hi' with h1 | h1
  · have := hinj i (by omega) n le_rfl h1
    omega
  rcases hj' with h2 | h2
  · have := hinj j (by omega) n le_rfl h2
    omega
  have := hinj i (by omega) j (by omega) (h1.trans h2.symm)
  subst this
  exact hne _ (hiq.symm.trans hjq)
