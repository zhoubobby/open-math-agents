import OMAStatements.S_mo_153059
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_153059.main := by
  have hg : ∀ n, (fun c : Fin n → ℤ => ∑ i : Fin n, c i * 3 ^ (i : ℕ) + ∑ i : Fin n, (3 : ℤ) ^ (i : ℕ)) =
      fun c : Fin n → ℤ => ∑ i : Fin n, (c i + 1) * 3 ^ (i : ℕ) := by
    intro n
    funext c
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hs : ∀ n (c : Fin (n + 1) → ℤ), ∑ i : Fin (n + 1), (c i + 1) * 3 ^ (i : ℕ) =
      (c 0 + 1) + 3 * ∑ i : Fin n, (c i.succ + 1) * 3 ^ (i : ℕ) := by
    intro n c
    rw [Fin.sum_univ_succ, Finset.mul_sum]
    congr 1
    · simp
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [Fin.val_succ, pow_succ]
      ring
  intro n
  rw [hg]
  induction n with
  | zero =>
    refine ⟨fun c _ => by simp, fun c _ c' _ _ => funext (fun i => i.elim0), ?_⟩
    intro y hy
    simp only [Set.mem_Ico, pow_zero] at hy
    refine ⟨fun _ => 0, fun i => i.elim0, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    omega
  | succ n ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      have h1 := ih.mapsTo (x := fun i => c i.succ) (fun i => hc i.succ)
      have h0 := hc 0
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0
      simp only [Set.mem_Ico] at h1 ⊢
      rw [hs, pow_succ]
      generalize (3 : ℤ) ^ n = P at *
      generalize ∑ i : Fin n, (c i.succ + 1) * 3 ^ (i : ℕ) = x at *
      omega
    · intro c hc c' hc' h
      simp only at h
      rw [hs, hs] at h
      have h0 := hc 0
      have h0' := hc' 0
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0 h0'
      have he : c 0 = c' 0 := by omega
      have hx : ∑ i : Fin n, (c i.succ + 1) * 3 ^ (i : ℕ) =
          ∑ i : Fin n, (c' i.succ + 1) * 3 ^ (i : ℕ) := by omega
      have ht := ih.injOn (x₁ := fun i => c i.succ) (x₂ := fun i => c' i.succ)
        (fun i => hc i.succ) (fun i => hc' i.succ) hx
      funext i
      refine Fin.cases he (fun j => ?_) i
      exact congrFun ht j
    · intro y hy
      simp only [Set.mem_Ico, pow_succ] at hy
      have hy3 : y / 3 ∈ Set.Ico (0 : ℤ) (3 ^ n) := by
        simp only [Set.mem_Ico]
        generalize (3 : ℤ) ^ n = P at hy ⊢
        omega
      obtain ⟨x, hx, hxe⟩ := ih.surjOn hy3
      refine ⟨Fin.cons (y % 3 - 1) x, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Fin.cons_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
          omega
        · simpa only [Fin.cons_succ] using hx j
      · simp only at hxe ⊢
        rw [hs]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [hxe]
        omega
