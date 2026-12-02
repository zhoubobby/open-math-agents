import OMAStatements.S_oeis_a279048
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a279048.main := by
  intro n hn
  have hbits : ∀ q : ℕ, ∑ i ∈ q.bitIndices.toFinset, 2 ^ i = q := by
    intro q
    rw [List.sum_toFinset _ Nat.bitIndices_nodup]
    exact Nat.sum_map_two_pow_bitIndices q
  refine ⟨n, fun m hm0 hmle => ?_⟩
  have hK : n < 2 ^ n := Nat.lt_two_pow_self
  set q := m / n
  set r := m % n
  have hr : r < n := Nat.mod_lt m hn
  have hq : q ≤ 2 ^ n := by
    apply Nat.div_le_of_le_mul
    rw [mul_comm]; exact hmle
  let A := q.bitIndices.toFinset.image (fun i => 2 ^ i * n)
  let B := r.bitIndices.toFinset.image (fun j => 2 ^ j)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, B, Finset.mem_image, List.mem_toFinset] at hxA hxB
    obtain ⟨i, _, rfl⟩ := hxA
    obtain ⟨j, hj, hji⟩ := hxB
    have h1 : 2 ^ j ≤ r := Nat.two_pow_le_of_mem_bitIndices hj
    have h2 : n ≤ 2 ^ i * n := Nat.le_mul_of_pos_left n (Nat.two_pow_pos i)
    omega
  refine ⟨A ∪ B, ?_, ?_⟩
  · intro d hd
    rw [Finset.mem_union] at hd
    rcases hd with hd | hd
    · simp only [A, Finset.mem_image, List.mem_toFinset] at hd
      obtain ⟨i, hi, rfl⟩ := hd
      have : 2 ^ i ≤ 2 ^ n := (Nat.two_pow_le_of_mem_bitIndices hi).trans hq
      have hin : i ≤ n := (Nat.pow_le_pow_iff_right (by norm_num)).mp this
      exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 hin) n
    · simp only [B, Finset.mem_image, List.mem_toFinset] at hd
      obtain ⟨j, hj, rfl⟩ := hd
      have : 2 ^ j ≤ 2 ^ n := by
        have := Nat.two_pow_le_of_mem_bitIndices hj; omega
      have hjn : j ≤ n := (Nat.pow_le_pow_iff_right (by norm_num)).mp this
      exact (Nat.pow_dvd_pow 2 hjn).trans (dvd_mul_right _ _)
  · rw [Finset.sum_union hdisj]
    have sA : A.sum (fun d => d) = q * n := by
      simp only [A]
      rw [Finset.sum_image]
      · rw [← Finset.sum_mul, hbits]
      · intro i _ j _ hij
        have := Nat.eq_of_mul_eq_mul_right hn hij
        exact Nat.pow_right_injective (le_refl 2) this
    have sB : B.sum (fun d => d) = r := by
      simp only [B]
      rw [Finset.sum_image]
      · exact hbits r
      · intro i _ j _ hij
        exact Nat.pow_right_injective (le_refl 2) hij
    rw [sA, sB, mul_comm]
    exact Nat.div_add_mod m n
