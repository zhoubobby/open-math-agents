import OMAStatements.S_mo_214373
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_214373.main := by
  intro n
  let x : Fin (2 ^ n) → (Fin n → ZMod 3) := fun i m => if Nat.testBit i.val m.val then 1 else 0
  have hinj : Function.Injective x := by
    intro i j hij
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro m
    by_cases hm : m < n
    · have := congrFun hij ⟨m, hm⟩
      simp only [x] at this
      by_cases h1 : Nat.testBit i.val m <;> by_cases h2 : Nat.testBit j.val m <;>
        simp [h1, h2] at this ⊢
    · have hi : i.val < 2 ^ m :=
        lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hm))
      have hj : j.val < 2 ^ m :=
        lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hm))
      rw [Nat.testBit_eq_false_of_lt hi, Nat.testBit_eq_false_of_lt hj]
  refine ⟨x, hinj, fun i m => ?_, fun i j k hne heq => ?_⟩
  · simp only [x]; split_ifs <;> simp
  · have hcoord : ∀ m, x j m = x i m ∧ x k m = x i m := by
      intro m
      have := congrFun heq m
      simp only [Pi.add_apply, x] at this ⊢
      by_cases h1 : Nat.testBit i.val m.val <;> by_cases h2 : Nat.testBit j.val m.val <;>
        by_cases h3 : Nat.testBit k.val m.val <;> simp [h1, h2, h3] at this ⊢ <;> revert this <;>
        decide
    have hj : j = i := hinj (funext fun m => (hcoord m).1)
    have hk : k = i := hinj (funext fun m => (hcoord m).2)
    exact hne ⟨hj.symm, hj.trans hk.symm⟩
