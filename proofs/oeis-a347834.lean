import OMAStatements.S_oeis_a347834
import Mathlib

open OMA.S_oeis_a347834 in
theorem OMA.solution : type_of% @OMA.S_oeis_a347834.main := by
  have h0 : ∀ k, A k 0 = 2 * (k + k / 3) - 1 := by intro k; simp [A]
  have hrec : ∀ k n, A k (n + 1) = 4 * A k n + 1 := by
    intro k n
    have hm : 4 ^ n % 3 = 1 := by
      rw [Nat.pow_mod]; norm_num
    set t := 4 ^ n / 3
    have hp : 4 ^ n = 3 * t + 1 := by
      have := Nat.div_add_mod (4 ^ n) 3
      omega
    simp only [A, pow_succ, hp]
    set c := 2 * (k + k / 3) - 1
    have e1 : (3 * t + 1 - 1) / 3 = t := by omega
    have e2 : ((3 * t + 1) * 4 - 1) / 3 = 4 * t + 1 := by omega
    rw [e1, e2]
    ring
  have hodd : ∀ k n, 1 ≤ k → A k n % 2 = 1 := by
    intro k n hk
    induction n with
    | zero => rw [h0]; omega
    | succ n ih => rw [hrec]; omega
  have h5 : ∀ k n, 1 ≤ k → A k (n + 1) % 8 = 5 := by
    intro k n hk
    rw [hrec]
    have := hodd k n hk
    omega
  have hroot : ∀ k, 1 ≤ k → A k 0 % 8 ≠ 5 := by
    intro k hk; rw [h0]; omega
  have hinj : ∀ n k k' n', 1 ≤ k → 1 ≤ k' → A k n = A k' n' → k = k' ∧ n = n' := by
    intro n
    induction n with
    | zero =>
      intro k k' n' hk hk' h
      rcases n' with _ | m
      · rw [h0, h0] at h
        exact ⟨by omega, rfl⟩
      · exfalso
        have := h5 k' m hk'
        have := hroot k hk
        omega
    | succ m ih =>
      intro k k' n' hk hk' h
      rcases n' with _ | m'
      · exfalso
        have := h5 k m hk
        have := hroot k' hk'
        omega
      · rw [hrec, hrec] at h
        have := ih k k' m' hk hk' (by omega)
        exact ⟨this.1, by rw [this.2]⟩
  have hex : ∀ N, N % 2 = 1 → ∃ k n, 1 ≤ k ∧ A k n = N := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro hN
      by_cases h8 : N % 8 = 5
      · obtain ⟨k, n, hk, hA⟩ := ih ((N - 1) / 4) (by omega) (by omega)
        exact ⟨k, n + 1, hk, by rw [hrec, hA]; omega⟩
      · have : N % 8 = 1 ∨ N % 8 = 3 ∨ N % 8 = 7 := by omega
        rcases this with h | h | h
        · exact ⟨3 * (N / 8) + 1, 0, by omega, by rw [h0]; omega⟩
        · exact ⟨3 * (N / 8) + 2, 0, by omega, by rw [h0]; omega⟩
        · exact ⟨3 * (N / 8) + 3, 0, by omega, by rw [h0]; omega⟩
  intro N hN
  have hN2 : N % 2 = 1 := Nat.odd_iff.mp hN
  obtain ⟨k, n, hk, hA⟩ := hex N hN2
  refine ⟨(k, n), ⟨hk, hA⟩, ?_⟩
  rintro ⟨k', n'⟩ ⟨hk', hA'⟩
  have := hinj n' k' k n hk' hk (hA'.trans hA.symm)
  rw [this.1, this.2]
