import OMAStatements.S_mo_164689
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_164689.main := by
  intro q a hq hcop N
  haveI : NeZero q := ⟨hq.ne'⟩
  have hu : IsUnit ((a : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr hcop
  obtain ⟨p, hp1, hp2, hp3⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu N
  exact ⟨p, hp1, hp2, (ZMod.natCast_eq_natCast_iff' p a q).mp hp3⟩
