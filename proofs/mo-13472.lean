import OMAStatements.S_mo_13472
import Mathlib

open NumberField in
theorem OMA.solution : type_of% @OMA.S_mo_13472.main := by
  intro K _ _ a ha hroot n
  classical
  have hN : ∀ d, 0 < d → Algebra.norm ℤ (a ^ d - 1) ≠ 0 := by
    intro d hd
    rw [Ne, Algebra.norm_eq_zero_iff]
    exact sub_ne_zero.mpr (hroot d hd)
  have hr : 0 < Module.finrank ℤ (𝓞 K) := Module.finrank_pos
  apply Set.Finite.subset (Set.Finite.biUnion (Finset.Icc 1 n).finite_toSet
    (fun d _ => ((Algebra.norm ℤ (a ^ d - 1)).natAbs.divisors : Set ℕ).toFinite))
  rintro p ⟨hp, d, hd0, hdn, hpow⟩
  simp only [Set.mem_iUnion, Finset.coe_Icc, Set.mem_Icc, Finset.mem_coe, exists_prop]
  refine ⟨d, ⟨hd0, hdn⟩, ?_⟩
  rw [← map_pow, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq,
    Ideal.mem_span_singleton] at hpow
  have hdvd := map_dvd (Algebra.norm ℤ) hpow
  rw [show ((p : 𝓞 K)) = algebraMap ℤ (𝓞 K) (p : ℤ) by simp, Algebra.norm_algebraMap] at hdvd
  have hdvd' : (p : ℤ) ∣ Algebra.norm ℤ (a ^ d - 1) := (dvd_pow_self _ hr.ne').trans hdvd
  rw [Nat.mem_divisors]
  exact ⟨Int.natCast_dvd.mp hdvd', Int.natAbs_ne_zero.mpr (hN d hd0)⟩
