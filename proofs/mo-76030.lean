import OMAStatements.S_mo_76030
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_76030.main := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  classical
  let g : ℕ → ℚ := fun d => ((p : ℚ) - 1) / (d : ℚ)
  have hcop : ∀ a ∈ Finset.Icc 1 (p - 1), Nat.Coprime a p := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hre : ∑ a ∈ Finset.Icc 1 (p - 1), g (orderOf ((a : ℕ) : ZMod p)) =
      ∑ u : (ZMod p)ˣ, g (orderOf u) := by
    refine Finset.sum_bij (fun a ha => ZMod.unitOfCoprime a (hcop a ha))
      (fun a ha => Finset.mem_univ _) ?_ ?_ ?_
    · intro a ha b hb hab
      have := congrArg (fun u : (ZMod p)ˣ => ((u : ZMod p)).val) hab
      simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast] at this
      rw [Finset.mem_Icc] at ha hb
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    · intro u _
      refine ⟨(u : ZMod p).val, ?_, ?_⟩
      · rw [Finset.mem_Icc]
        have h1 : (u : ZMod p).val ≠ 0 := by
          rw [Ne, ZMod.val_eq_zero]; exact u.ne_zero
        have h2 := ZMod.val_lt (u : ZMod p)
        omega
      · apply Units.ext
        simp
    · intro a ha
      simp only [g]
      congr 2
      rw [← orderOf_units, ZMod.coe_unitOfCoprime]
  have hfib : ∑ u : (ZMod p)ˣ, g (orderOf u) =
      ∑ d ∈ (p - 1).divisors, (Nat.totient d : ℚ) * g d := by
    have hmaps : ∀ u ∈ (Finset.univ : Finset (ZMod p)ˣ), orderOf u ∈ (p - 1).divisors := by
      intro u _
      rw [Nat.mem_divisors]
      refine ⟨?_, by have := hp.two_le; omega⟩
      rw [← ZMod.card_units p]
      exact orderOf_dvd_card
    rw [← Finset.sum_fiberwise_of_maps_to' hmaps g]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hdv : d ∣ Fintype.card (ZMod p)ˣ := by
      rw [ZMod.card_units p]; exact Nat.dvd_of_mem_divisors hd
    exact_mod_cast IsCyclic.card_orderOf_eq_totient hdv
  rw [show (fun a => ((p : ℚ) - 1) / (orderOf ((a : ℕ) : ZMod p) : ℚ)) =
      fun a => g (orderOf ((a : ℕ) : ZMod p)) from rfl, hre, hfib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [g]
  ring
