import OMAStatements.S_arxiv_2308_02649
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_02649.main := by
  intro n σ hσ i hi
  have hrevne : ∀ k : Fin (2 * n), Fin.rev k ≠ k := by
    intro k h
    have h' := congrArg Fin.val h
    rw [Fin.val_rev] at h'
    have := k.isLt
    omega
  set j := σ i with hj
  let μ : Fin (2 * n) → ℤ := fun k => if k = j then 1 else if k = Fin.rev j then -1 else 0
  have hμle : ∀ k, μ k ≤ 1 := by
    intro k; simp only [μ]; split_ifs <;> norm_num
  have hμj : μ j = 1 := by simp [μ]
  have hμrj : μ (Fin.rev j) = -1 := by simp [μ, hrevne j]
  have hμ : μ ∈ OMA.S_arxiv_2308_02649.X0 n := by
    refine ⟨0, fun k _ => ?_⟩
    simp only [μ]
    have := k.isLt
    have := j.isLt
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 <;>
      simp only [Fin.ext_iff, Fin.val_rev] at * <;> omega
  obtain ⟨w, hw⟩ := hσ μ hμ
  simp only [OMA.S_arxiv_2308_02649.act] at hw
  suffices hrev : σ (Fin.rev i) = Fin.rev (σ i) by
    rw [hrev, Fin.val_rev]
    have := (σ i).isLt
    omega
  by_contra hne
  have hne1 : σ (Fin.rev i) ≠ j := by
    intro h
    exact hrevne i (σ.injective h)
  have h0 : μ (σ (Fin.rev i)) = 0 := by
    simp only [μ]
    rw [if_neg hne1, if_neg hne]
  have hw1 : w = 1 := by
    have := hw i hi
    rw [← hj, hμj, h0] at this
    omega
  set m := σ.symm (Fin.rev j) with hm
  have hσm : σ m = Fin.rev j := by simp [hm]
  by_cases hmn : (m : ℕ) < n
  · have := hw m hmn
    rw [hσm, hμrj] at this
    have := hμle (σ (Fin.rev m))
    omega
  · have hk : ((Fin.rev m : Fin (2 * n)) : ℕ) < n := by
      rw [Fin.val_rev]; have := m.isLt; omega
    have := hw (Fin.rev m) hk
    rw [Fin.rev_rev, hσm, hμrj] at this
    have := hμle (σ (Fin.rev m))
    omega
