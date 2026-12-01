import OMAStatements.S_mo_487112
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_487112.main := by
  intro p hp hp2 hhalf
  have hw : Int.ModEq (p : ℤ) ((p - 1).factorial : ℤ) (-1) := by
    haveI := Fact.mk hp
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    exact ZMod.wilsons_lemma (p := p)
  apply Nat.sInf_le
  refine ⟨by omega, ?_⟩
  have h2 : 2 * ((p - 1) / 2) = p - 1 := by
    have := hp.eq_one_or_self_of_dvd 2
    rcases hp.eq_two_or_odd with h | h
    · omega
    · omega
  rw [h2]
  exact hhalf.trans hw.symm
