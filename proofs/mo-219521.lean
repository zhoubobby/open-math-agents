import OMAStatements.S_mo_219521
import Mathlib

open OMA.S_mo_219521 in
theorem OMA.solution : type_of% @OMA.S_mo_219521.main := by
  refine ⟨?_, ?_⟩
  · rintro ⟨b, h1, h2, h3⟩
    have red : ∀ n : ℕ, n ≤ 3 → ∀ b : ℕ → Bool,
        IsDeBruijn n b ↔ IsDeBruijn n (fun k => b (k % 8)) := by
      intro n hn b
      have h8 : 2 ^ n ≤ 8 := by
        calc 2 ^ n ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hn
          _ = 8 := by norm_num
      have : (fun i : Fin (2 ^ n) => fun j : Fin n => b ((i.val + j.val) % 2 ^ n)) =
          (fun i : Fin (2 ^ n) => fun j : Fin n => b ((i.val + j.val) % 2 ^ n % 8)) := by
        funext i j
        rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) h8)]
      unfold IsDeBruijn
      rw [this]
    rw [red 1 (by norm_num)] at h1
    rw [red 2 (by norm_num)] at h2
    rw [red 3 (by norm_num)] at h3
    have hdec : ∀ v : Fin 8 → Bool,
        ¬ (IsDeBruijn 1 (fun k => v ⟨k % 8, Nat.mod_lt _ (by norm_num)⟩) ∧
          IsDeBruijn 2 (fun k => v ⟨k % 8, Nat.mod_lt _ (by norm_num)⟩) ∧
          IsDeBruijn 3 (fun k => v ⟨k % 8, Nat.mod_lt _ (by norm_num)⟩)) := by
      unfold IsDeBruijn
      decide +kernel
    exact hdec (fun i => b i) ⟨h1, h2, h3⟩
  · refine ⟨fun i => Nat.testBit 48262 i, ?_, ?_, ?_⟩ <;> unfold IsDeBruijn <;> decide +kernel
