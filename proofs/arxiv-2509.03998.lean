import OMAStatements.S_arxiv_2509_03998
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_03998.main := by
  have key : ∀ (c : ℤ), Odd c → ∀ (n : ℕ) (x y : ℤ), x.natAbs ≤ n →
      2 * y ^ 2 = x ^ 2 * c → x = 0 := by
    intro c hc n
    induction n with
    | zero =>
      intro x y hx _
      exact Int.natAbs_eq_zero.mp (Nat.le_zero.mp hx)
    | succ n ih =>
      intro x y hx h
      by_contra hx0
      have hxe : Even x := by
        by_contra hodd
        have hxo : Odd x := Int.not_even_iff_odd.mp hodd
        have h1 : Odd (x ^ 2 * c) := (hxo.pow).mul hc
        rw [← h] at h1
        exact (Int.not_odd_iff_even.mpr (even_two_mul _)) h1
      obtain ⟨a, ha⟩ := hxe
      have h' : 2 * y ^ 2 = 4 * (a ^ 2 * c) := by
        rw [h, ha]
        ring
      have hye : Even y := by
        by_contra hodd
        have hyo : Odd y := Int.not_even_iff_odd.mp hodd
        have h2 : y ^ 2 = 2 * (a ^ 2 * c) := by linarith
        have h3 : Odd (y ^ 2) := hyo.pow
        rw [h2] at h3
        exact (Int.not_odd_iff_even.mpr (even_two_mul _)) h3
      obtain ⟨b, hb⟩ := hye
      have h4 : 2 * b ^ 2 = a ^ 2 * c := by
        have e : y ^ 2 = 4 * b ^ 2 := by
          rw [hb]
          ring
        rw [e] at h'
        linarith
      have ha0 : a = 0 := ih a b (by omega) h4
      apply hx0
      rw [ha, ha0]
      rfl
  intro x y
  constructor
  · intro h
    have hx : x = 0 := key (2 * x + 1) ⟨x, by ring⟩ x.natAbs x y le_rfl h
    subst hx
    refine ⟨rfl, ?_⟩
    simpa using h
  · rintro ⟨rfl, rfl⟩
    norm_num
