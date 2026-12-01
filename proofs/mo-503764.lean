import OMAStatements.S_mo_503764
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_503764.main := by
  intro p hp
  haveI := Fact.mk hp
  have hdvd : ((1 + ∑ k ∈ Finset.Ico 1 p, k ^ (p - 1) : ℕ) : ZMod p) = 0 := by
    push_cast
    have h : ∀ k ∈ Finset.Ico 1 p, ((k : ZMod p)) ^ (p - 1) = 1 := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      apply ZMod.pow_card_sub_one_eq_one
      intro h0
      have hd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h0
      have := Nat.le_of_dvd (by omega) hd
      omega
    rw [Finset.sum_congr rfl h]
    have hc : ((1 + (p - 1) : ℕ) : ZMod p) = 0 := by
      have e : 1 + (p - 1) = p := by
        have := hp.pos
        omega
      rw [e]
      exact ZMod.natCast_self p
    simpa using hc
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ p).mp hdvd)
