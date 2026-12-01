import OMAStatements.S_mo_134577
import Mathlib

open OMA.S_mo_134577

theorem OMA.solution : type_of% @OMA.S_mo_134577.main := by
  have key : ∀ n ≤ 8, (partitions n).val.map evenParts = (partitions n).val.map largestRepeated ∧
      (partitions n).val.map evenParts = (partitions n).val.map halfMult := by
    decide +kernel
  intro n hn k
  obtain ⟨h1, h2⟩ := key n hn
  have e : ∀ f : (Fin n → ℕ) → ℕ, ((partitions n).filter fun a => f a = k).card =
      Multiset.count k ((partitions n).val.map f) := by
    intro f
    rw [Multiset.count_map, Finset.card, Finset.filter_val]
    congr 1
    apply Multiset.filter_congr
    intro x _
    exact eq_comm
  rw [e, e, e]
  exact ⟨by rw [h1], by rw [h2]⟩
