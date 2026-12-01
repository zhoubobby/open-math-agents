import OMAStatements.S_mo_450256
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_450256.main := by
  intro m arity hpos
  let c : (v : Fin m) → Fin (arity v) → (Fin m → ℕ) → (Fin m → ℕ) :=
    fun v i x => Function.update x v (arity v * x v + i)
  have hdiv : ∀ (k a i : ℕ), 0 < k → i < k → (k * a + i) / k = a := by
    intro k a i hk hi
    rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hi, add_zero]
  have hmod : ∀ (k a i : ℕ), i < k → (k * a + i) % k = i := by
    intro k a i hi
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  have hinj : ∀ v (i j : Fin (arity v)) x z, c v i x = c v j z → i = j ∧ x = z := by
    intro v i j x z h
    have hv := congrFun h v
    simp only [c, Function.update_self] at hv
    have h1 : (i : ℕ) = j := by
      have := congrArg (· % arity v) hv
      simp only [hmod _ _ _ i.2, hmod _ _ _ j.2] at this
      exact this
    have h2 : x v = z v := by
      have := congrArg (· / arity v) hv
      simp only [hdiv _ _ _ (hpos v) i.2, hdiv _ _ _ (hpos v) j.2] at this
      exact this
    refine ⟨Fin.ext h1, ?_⟩
    funext u
    by_cases hu : u = v
    · subst hu; exact h2
    · have := congrFun h u
      simp only [c, Function.update_of_ne hu] at this
      exact this
  refine ⟨fun v i => {p | p.2 = c v i p.1}, fun v i => {p | p.1 = c v i p.2}, ?_, ?_, ?_, ?_⟩
  · intro v i j hij
    ext ⟨x, z⟩
    simp only [SetRel.mem_comp, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨y, h1, h2⟩
    exact hij (hinj v i j x z (h1.symm.trans h2)).1
  · intro v i
    ext ⟨x, z⟩
    simp only [SetRel.mem_comp, Set.mem_ofPred_eq, SetRel.mem_id]
    constructor
    · rintro ⟨y, h1, h2⟩
      exact (hinj v i i x z (h1.symm.trans h2)).2
    · rintro rfl
      exact ⟨c v i x, rfl, rfl⟩
  · intro v
    ext ⟨x, z⟩
    simp only [Set.mem_iUnion, SetRel.mem_comp, Set.mem_ofPred_eq, SetRel.mem_id]
    constructor
    · rintro ⟨i, y, h1, h2⟩
      rw [h1, h2]
    · rintro rfl
      have hx : x = c v ⟨x v % arity v, Nat.mod_lt _ (hpos v)⟩ (Function.update x v (x v / arity v)) := by
        simp only [c, Function.update_self, Function.update_idem]
        rw [Nat.div_add_mod, Function.update_eq_self]
      exact ⟨⟨x v % arity v, Nat.mod_lt _ (hpos v)⟩, Function.update x v (x v / arity v), hx, hx⟩
  · intro v w hvw i j
    ext ⟨x, z⟩
    simp only [SetRel.mem_comp, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, h1, h2⟩
      have hxz : c v i x = c w j z := h1.symm.trans h2
      have hxw : x w = arity w * z w + j := by
        have := congrFun hxz w
        simp only [c, Function.update_of_ne (Ne.symm hvw), Function.update_self] at this
        exact this
      refine ⟨Function.update x w (z w), ?_, ?_⟩
      · simp only [c, Function.update_self, Function.update_idem]
        rw [← hxw, Function.update_eq_self]
      · funext u
        have := congrFun hxz u
        simp only [c] at this ⊢
        by_cases huv : u = v
        · subst huv
          simp only [Function.update_self, Function.update_of_ne hvw] at this ⊢
          exact this.symm
        · by_cases huw : u = w
          · subst huw
            simp only [Function.update_self, Function.update_of_ne huv]
          · simp only [Function.update_of_ne huv, Function.update_of_ne huw] at this ⊢
            exact this.symm
    · rintro ⟨y, h1, h2⟩
      refine ⟨c v i x, rfl, ?_⟩
      rw [h1, h2]
      simp only [c]
      rw [Function.update_comm hvw]
      simp only [Function.update_of_ne hvw, Function.update_of_ne (Ne.symm hvw)]
