import OMAStatements.S_mo_71128
import Mathlib

open OMA.S_mo_71128

theorem OMA.solution : type_of% @OMA.S_mo_71128.main := by
  intro S Op s₀ step time size f C D hyp
  have hrun : ∀ (s : S) (ops : List Op) (o : Op),
      run step s (ops ++ [o]) = step (run step s ops) o := by
    intro s ops o
    induction ops generalizing s with
    | nil => rfl
    | cons p ps ih => exact ih (step s p)
  have htime : ∀ (s : S) (ops : List Op) (o : Op),
      totalTime step time s (ops ++ [o]) =
        totalTime step time s ops + time (run step s ops) o := by
    intro s ops o
    induction ops generalizing s with
    | nil => simp [totalTime, run]
    | cons p ps ih =>
      simp only [List.cons_append, totalTime, run]
      rw [ih]; ring
  have hbound : ∀ (s : S) (ops : List Op) (o : Op),
      totalBound step size f s (ops ++ [o]) =
        totalBound step size f s ops + f o (size (run step s ops)) := by
    intro s ops o
    induction ops generalizing s with
    | nil => simp [totalBound, run]
    | cons p ps ih =>
      simp only [List.cons_append, totalBound, run]
      rw [ih]; ring
  let val : List Op → ℝ := fun ops =>
    D + C * totalBound step size f s₀ ops - totalTime step time s₀ ops
  have hval : ∀ ops, 0 ≤ val ops := by
    intro ops; have := hyp ops; simp only [val]; linarith
  let V : S → Set ℝ := fun s => {v | ∃ ops, run step s₀ ops = s ∧ v = val ops}
  have hbdd : ∀ s, BddBelow (V s) := by
    intro s; refine ⟨0, ?_⟩; rintro v ⟨ops, -, rfl⟩; exact hval ops
  refine ⟨fun s => sInf (V s), fun s => ?_, ?_, fun ops o => ?_⟩
  · apply Real.sInf_nonneg
    rintro v ⟨ops, -, rfl⟩
    exact hval ops
  · have : D ∈ V s₀ := ⟨[], rfl, by simp [val, totalBound, totalTime]⟩
    exact csInf_le (hbdd s₀) this
  · have hmem : val (ops ++ [o]) ∈ V (step (run step s₀ ops) o) := ⟨ops ++ [o], hrun _ _ _, rfl⟩
    have h1 : sInf (V (step (run step s₀ ops) o)) ≤ val (ops ++ [o]) := csInf_le (hbdd _) hmem
    have h2 : sInf (V (step (run step s₀ ops) o)) - (C * f o (size (run step s₀ ops)) -
        time (run step s₀ ops) o) ≤ sInf (V (run step s₀ ops)) := by
      apply le_csInf (show (V (run step s₀ ops)).Nonempty from ⟨val ops, ops, rfl, rfl⟩)
      rintro v ⟨ops', hops', rfl⟩
      have hm : val (ops' ++ [o]) ∈ V (step (run step s₀ ops) o) :=
        ⟨ops' ++ [o], by rw [hrun, hops'], rfl⟩
      have := csInf_le (hbdd _) hm
      have e : val (ops' ++ [o]) = val ops' + (C * f o (size (run step s₀ ops)) -
          time (run step s₀ ops) o) := by
        simp only [val, htime, hbound, hops']; ring
      linarith
    linarith
