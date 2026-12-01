import OMAStatements.S_mo_304199
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_304199.main := by
  intro R _ _ V p ℓ hp hcop hℓ
  set H := V.toAddSubgroup with hH
  have hℓ0 : ℓ ≠ 0 := by
    rintro rfl
    rw [Nat.coprime_zero_right] at hcop
    exact hp.one_lt.ne' hcop
  have hkill : ∀ x : R ⧸ H, ℓ • x = 0 := by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H r =>
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, nsmul_eq_mul]
      exact V.mul_mem_right r hℓ
  have hfgR : AddGroup.FG R := Module.Finite.iff_addGroup_fg.mp inferInstance
  have hfg : AddGroup.FG (R ⧸ H) := AddGroup.fg_of_surjective (QuotientAddGroup.mk'_surjective H)
  have hfin : Finite (R ⧸ H) := AddCommGroup.finite_of_fg_isAddTorsion (R ⧸ H)
    (fun x => isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨ℓ, Nat.pos_of_ne_zero hℓ0, hkill x⟩)
  have hidx : H.index = Nat.card (R ⧸ H) := rfl
  refine ⟨?_, ?_⟩
  · rw [hidx]
    exact Nat.card_pos.ne'
  · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have := Fact.mk hp
    haveI := Fintype.ofFinite (R ⧸ H)
    rw [hidx, Nat.card_eq_fintype_card] at hd
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p hd
    have h2 := addOrderOf_dvd_of_nsmul_eq_zero (hkill x)
    rw [hx] at h2
    exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcop h2)
