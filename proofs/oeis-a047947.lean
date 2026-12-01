import OMAStatements.S_oeis_a047947
import Mathlib

open OMA.S_oeis_a047947 in
theorem OMA.solution : type_of% @OMA.S_oeis_a047947.main := by
  classical
  have mono : ∀ k k', k ≤ k' → widthMaximum k ≤ widthMaximum k' := by
    intro k k' hk
    unfold widthMaximum
    apply Finset.sup_mono
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
    exact ⟨hS.1.trans (Finset.range_mono hk), hS.2⟩
  have big : ∀ m : ℕ, 0 < m → m ≤ widthMaximum (m * m.factorial) := by
    intro m hm
    set M := m.factorial with hM
    have hMpos : 0 < M := Nat.factorial_pos m
    set S := (Finset.range m).image (fun i => i * M) with hS
    have hinj : Function.Injective (fun i : ℕ => i * M) := fun a b h =>
      Nat.eq_of_mul_eq_mul_right hMpos h
    have hcard : S.card = m := by
      rw [hS, Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hmem : S ∈ ((Finset.range (m * M)).powerset.filter
        (fun offsets => 0 ∈ offsets ∧ IsAdmissible offsets)) := by
      simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, ?_, ?_⟩
      · intro a ha
        simp only [hS, Finset.mem_image, Finset.mem_range] at ha ⊢
        obtain ⟨i, hi, rfl⟩ := ha
        exact Nat.mul_lt_mul_of_pos_right hi hMpos
      · simp only [hS, Finset.mem_image, Finset.mem_range]
        exact ⟨0, hm, by simp⟩
      · intro p hp
        by_cases hpm : p ≤ m
        · refine ⟨1, hp.one_lt, ?_⟩
          intro a ha
          simp only [hS, Finset.mem_image, Finset.mem_range] at ha
          obtain ⟨i, hi, rfl⟩ := ha
          have : p ∣ i * M := Dvd.dvd.mul_left (Nat.dvd_factorial hp.pos hpm) i
          rw [Nat.mod_eq_zero_of_dvd this]
          omega
        · have hlt : (S.image (fun a => a % p)).card < (Finset.range p).card := by
            rw [Finset.card_range]
            exact lt_of_le_of_lt (Finset.card_image_le.trans hcard.le) (by omega)
          obtain ⟨r, hr, hrn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          refine ⟨r, Finset.mem_range.mp hr, fun a ha h => hrn ?_⟩
          exact Finset.mem_image.mpr ⟨a, ha, h⟩
    have := Finset.le_sup (f := Finset.card) hmem
    rw [hcard] at this
    exact this
  have fin : ∀ n : ℕ, (widthsWithMaximum n).Finite := by
    intro n
    apply (Finset.range ((n + 1) * (n + 1).factorial)).finite_toSet.subset
    intro k hk
    simp only [widthsWithMaximum, Set.mem_ofPred_eq] at hk
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hge
    have h1 := big (n + 1) (Nat.succ_pos n)
    have h2 := mono _ _ (not_lt.mp hge)
    omega
  refine ⟨fun n => (fin n.1).toFinset.card, fun n => ⟨fin n.1, rfl⟩, ?_⟩
  intro a ha
  funext n
  obtain ⟨h, e⟩ := ha n
  exact e
