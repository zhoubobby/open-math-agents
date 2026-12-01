import OMAStatements.S_mo_127229
import Mathlib

open OMA.S_mo_127229

theorem OMA.solution : type_of% @OMA.S_mo_127229.main := by
  intro V _ G k c hk hodd hc hadj S hS
  by_contra h
  push Not at h
  obtain ⟨i, hi, j, hj, l, hl, hij, hil, hjl⟩ := Finset.two_lt_card.mp h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj hl
  have cyc : ∀ a b : Fin k, a ≠ b → c a ∈ S → c b ∈ S → CycAdj k a b := by
    intro a b hab ha hb
    by_contra hn
    exact hS _ ha _ hb ((hadj a b hab).mpr hn)
  have h1 := cyc i j hij hi hj
  have h2 := cyc i l hil hi hl
  have h3 := cyc j l hjl hj hl
  have v1 : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
  have v2 : (i : ℕ) ≠ l := fun e => hil (Fin.ext e)
  have v3 : (j : ℕ) ≠ l := fun e => hjl (Fin.ext e)
  have b1 := i.isLt
  have b2 := j.isLt
  have b3 := l.isLt
  unfold CycAdj at h1 h2 h3
  omega
