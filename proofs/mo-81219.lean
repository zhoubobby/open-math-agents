import OMAStatements.S_mo_81219
import Mathlib

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_81219.main := by
  intro p hp A _ hpA hperf σ f hD
  classical
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact ⟨0, Subsingleton.elim _ _⟩
  have : Fact p.Prime := ⟨hp⟩
  have : CharP A p := (CharP.charP_iff_prime_eq_zero hp).mpr hpA
  have hpd : ∀ i, pderiv i f = 0 := by
    intro i
    have := congrArg (fun ω => (KaehlerDifferential.mvPolynomialBasis A σ).repr ω i) hD
    simpa using this
  have hcoef : ∀ e i, coeff e f ≠ 0 → p ∣ e i := by
    intro e i hc
    by_contra hdvd
    have hei : 1 ≤ e i := by
      rcases Nat.eq_zero_or_pos (e i) with h | h
      · exact absurd (h ▸ dvd_zero p) hdvd
      · exact h
    have hm : (e - Finsupp.single i 1) + Finsupp.single i 1 = e := by
      ext j
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [Finsupp.single_apply, Ne.symm hj]
    have h0 := coeff_pderiv (i := i) f (e - Finsupp.single i 1)
    rw [hpd i, coeff_zero, hm] at h0
    have hmi : (((e - Finsupp.single i 1 : σ →₀ ℕ) i : ℕ) : A) + 1 = (e i : A) := by
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      exact_mod_cast congrArg (Nat.cast : ℕ → A) (Nat.sub_add_cancel hei)
    rw [hmi] at h0
    have hcop : Nat.Coprime (e i) p :=
      (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hdvd))
    have hb := Nat.gcd_eq_gcd_ab (e i) p
    rw [hcop] at hb
    have hb' := congrArg (Int.cast : ℤ → A) hb
    push_cast at hb'
    rw [hpA, zero_mul, add_zero] at hb'
    apply hc
    calc coeff e f = coeff e f * ((e i : A) * ((e i).gcdA p : A)) := by rw [← hb', mul_one]
      _ = (coeff e f * (e i : A)) * ((e i).gcdA p : A) := by ring
      _ = 0 := by rw [← h0, zero_mul]
  choose b hb using hperf
  let q : (σ →₀ ℕ) → (σ →₀ ℕ) := fun e => Finsupp.mapRange (fun k => k / p) (by simp) e
  refine ⟨∑ e ∈ f.support, monomial (q e) (b (coeff e f)), ?_⟩
  rw [sum_pow_char p, f.as_sum]
  conv_rhs => rw [← f.as_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hq : p • q e = e := by
    ext i
    simp only [q, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
    exact Nat.mul_div_cancel' (hcoef e i (mem_support_iff.mp he))
  rw [monomial_pow, hb, hq]
