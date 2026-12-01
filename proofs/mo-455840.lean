import OMAStatements.S_mo_455840
import Mathlib

open OMA.S_mo_455840 in
theorem OMA.solution : type_of% @OMA.S_mo_455840.main := by
  intro u h0 h1
  have hv0 : ∀ n q, n / 2 = q → n % 2 = 0 → u n = sub (u q) 0 := by
    intro n q hq hr
    have : n = 2 * q := by omega
    rw [this]; exact h0 q
  have hv1 : ∀ n q, n / 2 = q → n % 2 = 1 → u n = sub (u q) 1 := by
    intro n q hq hr
    have : n = 2 * q + 1 := by omega
    rw [this]; exact h1 q
  have hcl : ∀ w ∈ ({(0, 1, 1, 2, 1), (0, 1, 1, 2, 2), (0, 1, 1, 2, 3), (0, 1, 2, 3, 0), (0, 1, 3, 0, 2), (0, 2, 3, 0, 1), (0, 3, 0, 2, 3), (1, 1, 2, 1, 2), (1, 1, 2, 2, 3), (1, 1, 2, 3, 0), (1, 2, 1, 2, 3), (1, 2, 2, 3, 0), (1, 2, 3, 0, 1), (1, 2, 3, 0, 2), (1, 2, 3, 0, 3), (1, 3, 0, 2, 3), (2, 1, 2, 3, 0), (2, 2, 3, 0, 1), (2, 3, 0, 1, 1), (2, 3, 0, 1, 2), (2, 3, 0, 1, 3), (2, 3, 0, 2, 3), (2, 3, 0, 3, 0), (3, 0, 1, 1, 2), (3, 0, 1, 2, 3), (3, 0, 1, 3, 0), (3, 0, 2, 3, 0), (3, 0, 3, 0, 2)} : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4)), (sub w.1 0, sub w.1 1, sub w.2.1 0, sub w.2.1 1, sub w.2.2.1 0) ∈ ({(0, 1, 1, 2, 1), (0, 1, 1, 2, 2), (0, 1, 1, 2, 3), (0, 1, 2, 3, 0), (0, 1, 3, 0, 2), (0, 2, 3, 0, 1), (0, 3, 0, 2, 3), (1, 1, 2, 1, 2), (1, 1, 2, 2, 3), (1, 1, 2, 3, 0), (1, 2, 1, 2, 3), (1, 2, 2, 3, 0), (1, 2, 3, 0, 1), (1, 2, 3, 0, 2), (1, 2, 3, 0, 3), (1, 3, 0, 2, 3), (2, 1, 2, 3, 0), (2, 2, 3, 0, 1), (2, 3, 0, 1, 1), (2, 3, 0, 1, 2), (2, 3, 0, 1, 3), (2, 3, 0, 2, 3), (2, 3, 0, 3, 0), (3, 0, 1, 1, 2), (3, 0, 1, 2, 3), (3, 0, 1, 3, 0), (3, 0, 2, 3, 0), (3, 0, 3, 0, 2)} : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4)) ∧ (sub w.1 1, sub w.2.1 0, sub w.2.1 1, sub w.2.2.1 0, sub w.2.2.1 1) ∈ ({(0, 1, 1, 2, 1), (0, 1, 1, 2, 2), (0, 1, 1, 2, 3), (0, 1, 2, 3, 0), (0, 1, 3, 0, 2), (0, 2, 3, 0, 1), (0, 3, 0, 2, 3), (1, 1, 2, 1, 2), (1, 1, 2, 2, 3), (1, 1, 2, 3, 0), (1, 2, 1, 2, 3), (1, 2, 2, 3, 0), (1, 2, 3, 0, 1), (1, 2, 3, 0, 2), (1, 2, 3, 0, 3), (1, 3, 0, 2, 3), (2, 1, 2, 3, 0), (2, 2, 3, 0, 1), (2, 3, 0, 1, 1), (2, 3, 0, 1, 2), (2, 3, 0, 1, 3), (2, 3, 0, 2, 3), (2, 3, 0, 3, 0), (3, 0, 1, 1, 2), (3, 0, 1, 2, 3), (3, 0, 1, 3, 0), (3, 0, 2, 3, 0), (3, 0, 3, 0, 2)} : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4)) := by decide +kernel
  have hbase : ∀ a : Fin 4, sub a 0 = a → (a, sub a 1, sub (sub a 1) 0, sub (sub a 1) 1, sub (sub (sub a 1) 0) 0) ∈ ({(0, 1, 1, 2, 1), (0, 1, 1, 2, 2), (0, 1, 1, 2, 3), (0, 1, 2, 3, 0), (0, 1, 3, 0, 2), (0, 2, 3, 0, 1), (0, 3, 0, 2, 3), (1, 1, 2, 1, 2), (1, 1, 2, 2, 3), (1, 1, 2, 3, 0), (1, 2, 1, 2, 3), (1, 2, 2, 3, 0), (1, 2, 3, 0, 1), (1, 2, 3, 0, 2), (1, 2, 3, 0, 3), (1, 3, 0, 2, 3), (2, 1, 2, 3, 0), (2, 2, 3, 0, 1), (2, 3, 0, 1, 1), (2, 3, 0, 1, 2), (2, 3, 0, 1, 3), (2, 3, 0, 2, 3), (2, 3, 0, 3, 0), (3, 0, 1, 1, 2), (3, 0, 1, 2, 3), (3, 0, 1, 3, 0), (3, 0, 2, 3, 0), (3, 0, 3, 0, 2)} : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4)) := by decide +kernel
  have hW : ∀ k, (u (k), u (k + 1), u (k + 2), u (k + 3), u (k + 4)) ∈ ({(0, 1, 1, 2, 1), (0, 1, 1, 2, 2), (0, 1, 1, 2, 3), (0, 1, 2, 3, 0), (0, 1, 3, 0, 2), (0, 2, 3, 0, 1), (0, 3, 0, 2, 3), (1, 1, 2, 1, 2), (1, 1, 2, 2, 3), (1, 1, 2, 3, 0), (1, 2, 1, 2, 3), (1, 2, 2, 3, 0), (1, 2, 3, 0, 1), (1, 2, 3, 0, 2), (1, 2, 3, 0, 3), (1, 3, 0, 2, 3), (2, 1, 2, 3, 0), (2, 2, 3, 0, 1), (2, 3, 0, 1, 1), (2, 3, 0, 1, 2), (2, 3, 0, 1, 3), (2, 3, 0, 2, 3), (2, 3, 0, 3, 0), (3, 0, 1, 1, 2), (3, 0, 1, 2, 3), (3, 0, 1, 3, 0), (3, 0, 2, 3, 0), (3, 0, 3, 0, 2)} : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      have e0 : u 0 = sub (u 0) 0 := hv0 0 0 rfl rfl
      have e1 : u 1 = sub (u 0) 1 := hv1 1 0 rfl rfl
      have e2 : u 2 = sub (u 1) 0 := hv0 2 1 rfl rfl
      have e3 : u 3 = sub (u 1) 1 := hv1 3 1 rfl rfl
      have e4 : u 4 = sub (u 2) 0 := hv0 4 2 rfl rfl
      simp only [Nat.zero_add]
      rw [e4, e3, e2, e1]
      exact hbase (u 0) e0.symm
    · have hq := ih (k / 2) (by omega)
      have hc := hcl _ hq
      rcases Nat.mod_two_eq_zero_or_one k with hr | hr
      · have : (u (k), u (k + 1), u (k + 2), u (k + 3), u (k + 4)) = (sub (u (k / 2 + 0)) 0, sub (u (k / 2 + 0)) 1, sub (u (k / 2 + 1)) 0, sub (u (k / 2 + 1)) 1, sub (u (k / 2 + 2)) 0) := by
          simp only [Prod.mk.injEq]
          refine ⟨hv0 k (k / 2 + 0) (by omega) (by omega), hv1 (k + 1) (k / 2 + 0) (by omega) (by omega), hv0 (k + 2) (k / 2 + 1) (by omega) (by omega), hv1 (k + 3) (k / 2 + 1) (by omega) (by omega), hv0 (k + 4) (k / 2 + 2) (by omega) (by omega)⟩
        rw [this]
        simpa using hc.1
      · have : (u (k), u (k + 1), u (k + 2), u (k + 3), u (k + 4)) = (sub (u (k / 2 + 0)) 1, sub (u (k / 2 + 1)) 0, sub (u (k / 2 + 1)) 1, sub (u (k / 2 + 2)) 0, sub (u (k / 2 + 2)) 1) := by
          simp only [Prod.mk.injEq]
          refine ⟨hv1 k (k / 2 + 0) (by omega) (by omega), hv0 (k + 1) (k / 2 + 1) (by omega) (by omega), hv1 (k + 2) (k / 2 + 1) (by omega) (by omega), hv0 (k + 3) (k / 2 + 2) (by omega) (by omega), hv1 (k + 4) (k / 2 + 2) (by omega) (by omega)⟩
        rw [this]
        simpa using hc.2
  have hfin : ∀ w ∈ ({(0, 1, 1, 2, 1), (0, 1, 1, 2, 2), (0, 1, 1, 2, 3), (0, 1, 2, 3, 0), (0, 1, 3, 0, 2), (0, 2, 3, 0, 1), (0, 3, 0, 2, 3), (1, 1, 2, 1, 2), (1, 1, 2, 2, 3), (1, 1, 2, 3, 0), (1, 2, 1, 2, 3), (1, 2, 2, 3, 0), (1, 2, 3, 0, 1), (1, 2, 3, 0, 2), (1, 2, 3, 0, 3), (1, 3, 0, 2, 3), (2, 1, 2, 3, 0), (2, 2, 3, 0, 1), (2, 3, 0, 1, 1), (2, 3, 0, 1, 2), (2, 3, 0, 1, 3), (2, 3, 0, 2, 3), (2, 3, 0, 3, 0), (3, 0, 1, 1, 2), (3, 0, 1, 2, 3), (3, 0, 1, 3, 0), (3, 0, 2, 3, 0), (3, 0, 3, 0, 2)} : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4)), ∀ w' ∈ ({(0, 1, 1, 2, 1), (0, 1, 1, 2, 2), (0, 1, 1, 2, 3), (0, 1, 2, 3, 0), (0, 1, 3, 0, 2), (0, 2, 3, 0, 1), (0, 3, 0, 2, 3), (1, 1, 2, 1, 2), (1, 1, 2, 2, 3), (1, 1, 2, 3, 0), (1, 2, 1, 2, 3), (1, 2, 2, 3, 0), (1, 2, 3, 0, 1), (1, 2, 3, 0, 2), (1, 2, 3, 0, 3), (1, 3, 0, 2, 3), (2, 1, 2, 3, 0), (2, 2, 3, 0, 1), (2, 3, 0, 1, 1), (2, 3, 0, 1, 2), (2, 3, 0, 1, 3), (2, 3, 0, 2, 3), (2, 3, 0, 3, 0), (3, 0, 1, 1, 2), (3, 0, 1, 2, 3), (3, 0, 1, 3, 0), (3, 0, 2, 3, 0), (3, 0, 3, 0, 2)} : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4)), ([sub w.1 0, sub w.1 1, sub w.2.1 0, sub w.2.1 1, sub w.2.2.1 0, sub w.2.2.1 1, sub w.2.2.2.1 0, sub w.2.2.2.1 1] = [sub w'.1 0, sub w'.1 1, sub w'.2.1 0, sub w'.2.1 1, sub w'.2.2.1 0, sub w'.2.2.1 1, sub w'.2.2.2.1 0, sub w'.2.2.2.1 1] → w.1 = w'.1) ∧ ([sub w.1 1, sub w.2.1 0, sub w.2.1 1, sub w.2.2.1 0, sub w.2.2.1 1, sub w.2.2.2.1 0, sub w.2.2.2.1 1, sub w.2.2.2.2 0] = [sub w'.1 1, sub w'.2.1 0, sub w'.2.1 1, sub w'.2.2.1 0, sub w'.2.2.1 1, sub w'.2.2.2.1 0, sub w'.2.2.2.1 1, sub w'.2.2.2.2 0] → w.1 = w'.1) ∧ [sub w.1 0, sub w.1 1, sub w.2.1 0, sub w.2.1 1, sub w.2.2.1 0, sub w.2.2.1 1, sub w.2.2.2.1 0, sub w.2.2.2.1 1] ≠ [sub w'.1 1, sub w'.2.1 0, sub w'.2.1 1, sub w'.2.2.1 0, sub w'.2.2.1 1, sub w'.2.2.2.1 0, sub w'.2.2.2.1 1, sub w'.2.2.2.2 0] ∧ [sub w.1 1, sub w.2.1 0, sub w.2.1 1, sub w.2.2.1 0, sub w.2.2.1 1, sub w.2.2.2.1 0, sub w.2.2.2.1 1, sub w.2.2.2.2 0] ≠ [sub w'.1 0, sub w'.1 1, sub w'.2.1 0, sub w'.2.1 1, sub w'.2.2.1 0, sub w'.2.2.1 1, sub w'.2.2.2.1 0, sub w'.2.2.2.1 1] := by decide +kernel
  have hlist : ∀ i, [u i, u (i + 1), u (i + 2), u (i + 3), u (i + 4), u (i + 5), u (i + 6), u (i + 7)] = if i % 2 = 0 then [sub ((u ((i / 2)), u ((i / 2) + 1), u ((i / 2) + 2), u ((i / 2) + 3), u ((i / 2) + 4))).1 0, sub ((u ((i / 2)), u ((i / 2) + 1), u ((i / 2) + 2), u ((i / 2) + 3), u ((i / 2) + 4))).1 1, sub ((u ((i / 2)), u ((i / 2) + 1), u ((i / 2) + 2), u ((i / 2) + 3), u ((i / 2) + 4))).2.1 0, sub ((u ((i / 2)), u ((i / 2) + 1), u ((i / 2) + 2), u ((i / 2) + 3), u ((i / 2) + 4))).2.1 1, sub ((u ((i / 2)), u ((i / 2) + 1), u ((i / 2) + 2), u ((i / 2) + 3), u ((i / 2) + 4))).2.2.1 0, sub ((u ((i / 2)), u ((i / 2) + 1), u ((i / 2) + 2), u ((i / 2) + 3), u ((i / 2) + 4))).2.2.1 1, sub ((u ((i / 2)), u ((i / 2) + 1), u ((i / 2) + 2), u ((i / 2) + 3), u ((i / 2) + 4))).2.2.2.1 0, sub ((u ((i / 2)), u ((i / 2) + 1), u ((i / 2) + 2), u ((i / 2) + 3), u ((i / 2) + 4))).2.2.2.1 1] else [sub ((u ((i / 2)), u ((i / 2) + 1), u ((i / 2) + 2), u ((i / 2) + 3), u ((i / 2) + 4))).1 1, sub ((u ((i / 2)), u ((i / 2) + 1), u ((i / 2) + 2), u ((i / 2) + 3), u ((i / 2) + 4))).2.1 0, sub ((u ((i / 2)), u ((i / 2) + 1), u ((i / 2) + 2), u ((i / 2) + 3), u ((i / 2) + 4))).2.1 1, sub ((u ((i / 2)), u ((i / 2) + 1), u ((i / 2) + 2), u ((i / 2) + 3), u ((i / 2) + 4))).2.2.1 0, sub ((u ((i / 2)), u ((i / 2) + 1), u ((i / 2) + 2), u ((i / 2) + 3), u ((i / 2) + 4))).2.2.1 1, sub ((u ((i / 2)), u ((i / 2) + 1), u ((i / 2) + 2), u ((i / 2) + 3), u ((i / 2) + 4))).2.2.2.1 0, sub ((u ((i / 2)), u ((i / 2) + 1), u ((i / 2) + 2), u ((i / 2) + 3), u ((i / 2) + 4))).2.2.2.1 1, sub ((u ((i / 2)), u ((i / 2) + 1), u ((i / 2) + 2), u ((i / 2) + 3), u ((i / 2) + 4))).2.2.2.2 0] := by
    intro i
    rcases Nat.mod_two_eq_zero_or_one i with hr | hr
    · rw [if_pos (by omega)]
      simp only [List.cons.injEq, and_true]
      refine ⟨hv0 i (i / 2) (by omega) (by omega), hv1 (i + 1) (i / 2) (by omega) (by omega), hv0 (i + 2) (i / 2 + 1) (by omega) (by omega), hv1 (i + 3) (i / 2 + 1) (by omega) (by omega), hv0 (i + 4) (i / 2 + 2) (by omega) (by omega), hv1 (i + 5) (i / 2 + 2) (by omega) (by omega), hv0 (i + 6) (i / 2 + 3) (by omega) (by omega), hv1 (i + 7) (i / 2 + 3) (by omega) (by omega)⟩
    · rw [if_neg (by omega)]
      simp only [List.cons.injEq, and_true]
      refine ⟨hv1 i (i / 2) (by omega) (by omega), hv0 (i + 1) (i / 2 + 1) (by omega) (by omega), hv1 (i + 2) (i / 2 + 1) (by omega) (by omega), hv0 (i + 3) (i / 2 + 2) (by omega) (by omega), hv1 (i + 4) (i / 2 + 2) (by omega) (by omega), hv0 (i + 5) (i / 2 + 3) (by omega) (by omega), hv1 (i + 6) (i / 2 + 3) (by omega) (by omega), hv0 (i + 7) (i / 2 + 4) (by omega) (by omega)⟩
  intro i j hij
  have hl : [u i, u (i + 1), u (i + 2), u (i + 3), u (i + 4), u (i + 5), u (i + 6), u (i + 7)] =
      [u j, u (j + 1), u (j + 2), u (j + 3), u (j + 4), u (j + 5), u (j + 6), u (j + 7)] := by
    have := fun m (hm : m < 8) => hij m hm
    simp only [List.cons.injEq, and_true]
    exact ⟨by simpa using this 0 (by norm_num), this 1 (by norm_num), this 2 (by norm_num),
      this 3 (by norm_num), this 4 (by norm_num), this 5 (by norm_num), this 6 (by norm_num),
      this 7 (by norm_num)⟩
  rw [hlist i, hlist j] at hl
  have hf := hfin _ (hW (i / 2)) _ (hW (j / 2))
  rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
    rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;>
    simp only [hi, hj, if_true, if_false, one_ne_zero, zero_ne_one] at hl
  · exact ⟨by omega, by simpa using hf.1 hl⟩
  · exact absurd hl hf.2.2.1
  · exact absurd hl hf.2.2.2
  · exact ⟨by omega, by simpa using hf.2.1 hl⟩
