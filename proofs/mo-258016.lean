import OMAStatements.S_mo_258016
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_258016.main := by
  intro k x y h
  classical
  have hne : ∀ i, y i - x i ≠ 0 := by
    intro i h0
    have := h {i}
    rw [Finset.prod_singleton, h0, Int.natAbs_zero, Nat.primeFactors_zero, Finset.card_empty,
      Finset.card_singleton] at this
    omega
  let t : Fin k → Finset ℕ := fun i => (y i - x i).natAbs.primeFactors
  have hall : ∀ S : Finset (Fin k), S.card ≤ (S.biUnion t).card := by
    intro S
    refine le_trans (h S) (Finset.card_le_card ?_)
    intro q hq
    rw [Nat.mem_primeFactors] at hq
    obtain ⟨hqp, hqd, -⟩ := hq
    have hqz : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hqp
    have : (q : ℤ) ∣ ∏ i ∈ S, (y i - x i) := Int.natCast_dvd.mpr hqd
    obtain ⟨i, hiS, hi⟩ := (Prime.dvd_finset_prod_iff hqz _).mp this
    rw [Finset.mem_biUnion]
    refine ⟨i, hiS, ?_⟩
    rw [Nat.mem_primeFactors]
    exact ⟨hqp, Int.natCast_dvd.mp hi, Int.natAbs_ne_zero.mpr (hne i)⟩
  obtain ⟨p, hpinj, hpt⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  have hpp : ∀ i, (p i).Prime := fun i => (Nat.mem_primeFactors.mp (hpt i)).1
  have hpd : ∀ i, (p i : ℤ) ∣ y i - x i := fun i =>
    Int.natCast_dvd.mpr (Nat.mem_primeFactors.mp (hpt i)).2.1
  let r : Fin k → ℕ := fun i => ((-x i) % (p i : ℤ)).toNat
  have hcop : Set.Pairwise (Finset.univ : Finset (Fin k)) (Function.onFun Nat.Coprime p) := by
    intro i _ j _ hij
    exact (Nat.coprime_primes (hpp i) (hpp j)).mpr (fun e => hij (hpinj e))
  obtain ⟨a0, ha0⟩ := Nat.chineseRemainderOfFinset r p Finset.univ
    (fun i _ => (hpp i).ne_zero) hcop
  refine ⟨(a0 : ℤ), fun i => ?_⟩
  have hmod := ha0 i (Finset.mem_univ i)
  have hpos : (0 : ℤ) < (p i : ℤ) := by exact_mod_cast (hpp i).pos
  have hr : ((r i : ℕ) : ℤ) = (-x i) % (p i : ℤ) := by
    simp only [r]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
  have h1 : (p i : ℤ) ∣ (a0 : ℤ) + x i := by
    have e1 : (p i : ℤ) ∣ ((r i : ℕ) : ℤ) - (a0 : ℤ) := (Nat.modEq_iff_dvd).mp hmod
    have e2 : (p i : ℤ) ∣ (-x i) - (-x i) % (p i : ℤ) := by
      rw [Int.emod_def]; simp
    have key : -((a0 : ℤ) + x i) = (((r i : ℕ) : ℤ) - a0) + ((-x i) - (-x i) % (p i : ℤ)) := by
      rw [hr]; ring
    have e3 : (p i : ℤ) ∣ -((a0 : ℤ) + x i) := by rw [key]; exact dvd_add e1 e2
    exact (dvd_neg).mp e3
  have h2 : (p i : ℤ) ∣ (a0 : ℤ) + y i := by
    have key : (a0 : ℤ) + y i = ((a0 : ℤ) + x i) + (y i - x i) := by ring
    rw [key]; exact dvd_add h1 (hpd i)
  have hg : (p i : ℤ) ∣ ((Int.gcd ((a0 : ℤ) + x i) ((a0 : ℤ) + y i) : ℕ) : ℤ) :=
    Int.dvd_coe_gcd h1 h2
  have hg' : p i ∣ Int.gcd ((a0 : ℤ) + x i) ((a0 : ℤ) + y i) := Int.natCast_dvd_natCast.mp hg
  have hg0 : Int.gcd ((a0 : ℤ) + x i) ((a0 : ℤ) + y i) ≠ 0 := by
    intro h0
    rw [Int.gcd_eq_zero_iff] at h0
    apply hne i
    linarith [h0.1, h0.2]
  exact lt_of_lt_of_le (hpp i).one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hg0) hg')
