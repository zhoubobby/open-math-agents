import OMAStatements.S_mo_436350
import Mathlib

open OMA.S_mo_436350 in
theorem OMA.solution : type_of% @OMA.S_mo_436350.main := by
  intro k p hp hc hpr N z hz0 hzN
  have hNeq : N = ((List.finRange k).map p).prod := by
    simp only [N, List.ofFn_eq_map]
  have hlt : ∀ i r, lookup p hp hc i r < N := by
    intro i r
    rw [hNeq]
    exact Nat.chineseRemainderOfList_lt_prod _ _ _ hc (fun j _ => hp j)
  have hmodj : ∀ i r j, lookup p hp hc i r ≡ (if j = i then r else 0) [MOD p j] := by
    intro i r j
    exact (Nat.chineseRemainderOfList (fun j => if j = i then r else 0) p
      (List.finRange k) hc).2 j (List.mem_finRange j)
  have hcomb : ∀ l : List ℕ, (∀ a ∈ l, a < N) → combine N l < N ∧ combine N l ≡ l.sum [MOD N] := by
    intro l
    induction l with
    | nil =>
      intro _
      refine ⟨?_, ?_⟩
      · simp only [combine]; exact lt_of_le_of_lt (Nat.zero_le _) hz0 |>.trans hzN
      · simp [combine]; rfl
    | cons a t ih =>
      intro hl
      obtain ⟨h1, h2⟩ := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
      have ha := hl a List.mem_cons_self
      simp only [combine, List.sum_cons]
      split_ifs with hs
      · refine ⟨by omega, ?_⟩
        have e : a + combine N t - N + N = a + combine N t := Nat.sub_add_cancel hs
        have : a + combine N t - N ≡ a + combine N t [MOD N] := by
          conv_rhs => rw [← e]
          exact (Nat.add_modEq_right).symm
        exact this.trans (Nat.ModEq.add_left a h2)
      · exact ⟨by omega, Nat.ModEq.add_left a h2⟩
  set S := ∑ i, lookup p hp hc i (z % p i) with hS
  have hlist : (List.ofFn fun i => lookup p hp hc i (z % p i)).sum = S := by
    rw [List.sum_ofFn]
  obtain ⟨hc1, hc2⟩ := hcomb (List.ofFn fun i => lookup p hp hc i (z % p i)) (by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact hlt i _)
  rw [hlist] at hc2
  have hSz : S ≡ z [MOD N] := by
    rw [hNeq]
    apply (Nat.modEq_list_map_prod_iff hc).mpr
    intro j _
    rw [← ZMod.natCast_eq_natCast_iff, hS, Nat.cast_sum]
    have : ∀ i, ((lookup p hp hc i (z % p i) : ℕ) : ZMod (p j)) =
        if j = i then ((z % p j : ℕ) : ZMod (p j)) else 0 := by
      intro i
      have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hmodj i (z % p i) j)
      rw [this]
      split_ifs with h
      · subst h; rfl
      · simp
    simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [ZMod.natCast_eq_natCast_iff]
    exact Nat.mod_modEq z (p j)
  have hceq : combine N (List.ofFn fun i => lookup p hp hc i (z % p i)) = z :=
    Nat.ModEq.eq_of_lt_of_lt (hc2.trans hSz) hc1 hzN
  rw [hceq]
  have hodd : N % 2 = 1 := by
    have : Odd N := by
      simp only [N, List.prod_ofFn]
      apply Finset.prod_induction _ (fun n => Odd n) (fun a b ha hb => ha.mul hb) odd_one
      intro i _
      exact (hpr i).2
    exact Nat.odd_iff.mp this
  omega
