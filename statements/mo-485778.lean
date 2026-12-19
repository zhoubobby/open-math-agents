import Mathlib

/-!
# The finite subgroups PSU(3,3) and GL(3,2) of the Lie group G₂(ℂ)

Source: https://mathoverflow.net/questions/485778

Formalizes both questions concerning the finite subgroups `PSU(3,3) ≅ SU(3,3)` (order 6048,
since `gcd(3, 4) = 1`) and `GL(3,2) ≅ PSL(2,7)` (order 168) inside the complex Lie group
`G₂(ℂ) = Aut(Im(𝕆_ℂ), ×)`:

1. Structural facts: `dim_ℂ 𝔤₂ = 14`, `dim_ℂ 𝔰𝔩₃ = 8` (the stabilizer subalgebra of `e₀`),
   `𝔰𝔩₃` is closed under Lie bracket, and the center of `SU(3,3)` is trivial (`SU(3,3) ≅ PSU(3,3)`).
2. Question 1 (`PSU(3,3)`): There is a faithful embedding `φ : SU(3,3) →* GL(7, ℂ)` into
   `G₂(ℂ)` that acts irreducibly on `ℂ⁷` and irreducibly on `𝔤₂(ℂ)` (hence leaves no proper
   nonzero Lie subalgebra of `𝔤₂(ℂ)` invariant, i.e. is Lie primitive).
3. Question 2 (`GL(3,2)`): There are TWO non-conjugate faithful embeddings
   `φ_irr, φ_red : GL(3,2) →* GL(7, ℂ)` into `G₂(ℂ)`:
   - `φ_irr` (inside `PSU(3,3)`) acts irreducibly on `ℂ⁷` and is Lie primitive in `𝔤₂(ℂ)`.
   - `φ_red` (inside `SL(3, ℂ) ↪ G₂(ℂ)`) fixes `e₀`, is reducible on `ℂ⁷`, and is NOT Lie
     primitive (it preserves the 8-dimensional subalgebra `𝔰𝔩₃(ℂ) ⊊ 𝔤₂(ℂ)`).
-/

namespace OMA.S_mo_485778

/-- The finite field `𝔽₉ = 𝔽₃[i]` with `i² = -1`. -/
structure F9 where
  re : ZMod 3
  im : ZMod 3
  deriving DecidableEq

instance : CommRing F9 where
  add x y := ⟨x.re + y.re, x.im + y.im⟩
  zero := ⟨0, 0⟩
  neg x := ⟨-x.re, -x.im⟩
  sub x y := ⟨x.re - y.re, x.im - y.im⟩
  mul x y := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
  one := ⟨1, 0⟩
  nsmul n x := ⟨n • x.re, n • x.im⟩
  zsmul z x := ⟨z • x.re, z • x.im⟩
  add_assoc := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => congr_arg₂ F9.mk (add_assoc a1 a2 a3) (add_assoc b1 b2 b3)
  zero_add := fun ⟨a, b⟩ => congr_arg₂ F9.mk (zero_add a) (zero_add b)
  add_zero := fun ⟨a, b⟩ => congr_arg₂ F9.mk (add_zero a) (add_zero b)
  add_comm := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => congr_arg₂ F9.mk (add_comm a1 a2) (add_comm b1 b2)
  neg_add_cancel := fun ⟨a, b⟩ => congr_arg₂ F9.mk (neg_add_cancel a) (neg_add_cancel b)
  sub_eq_add_neg := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => congr_arg₂ F9.mk (sub_eq_add_neg a1 a2) (sub_eq_add_neg b1 b2)
  mul_assoc := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => congr_arg₂ F9.mk
    (by change (a1 * a2 - b1 * b2) * a3 - (a1 * b2 + b1 * a2) * b3 =
          a1 * (a2 * a3 - b2 * b3) - b1 * (a2 * b3 + b2 * a3); ring)
    (by change (a1 * a2 - b1 * b2) * b3 + (a1 * b2 + b1 * a2) * a3 =
          a1 * (a2 * b3 + b2 * a3) + b1 * (a2 * a3 - b2 * b3); ring)
  one_mul := fun ⟨a, b⟩ => congr_arg₂ F9.mk
    (by change (1 : ZMod 3) * a - 0 * b = a; ring)
    (by change (1 : ZMod 3) * b + 0 * a = b; ring)
  mul_one := fun ⟨a, b⟩ => congr_arg₂ F9.mk
    (by change a * (1 : ZMod 3) - b * 0 = a; ring)
    (by change a * 0 + b * (1 : ZMod 3) = b; ring)
  mul_comm := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => congr_arg₂ F9.mk
    (by change a1 * a2 - b1 * b2 = a2 * a1 - b2 * b1; ring)
    (by change a1 * b2 + b1 * a2 = a2 * b1 + b2 * a1; ring)
  left_distrib := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => congr_arg₂ F9.mk
    (by change a1 * (a2 + a3) - b1 * (b2 + b3) = (a1 * a2 - b1 * b2) + (a1 * a3 - b1 * b3); ring)
    (by change a1 * (b2 + b3) + b1 * (a2 + a3) = (a1 * b2 + b1 * a2) + (a1 * b3 + b1 * a3); ring)
  right_distrib := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => congr_arg₂ F9.mk
    (by change (a1 + a2) * a3 - (b1 + b2) * b3 = (a1 * a3 - b1 * b3) + (a2 * a3 - b2 * b3); ring)
    (by change (a1 + a2) * b3 + (b1 + b2) * a3 = (a1 * b3 + b1 * a3) + (a2 * b3 + b2 * a3); ring)
  zero_mul := fun ⟨a, b⟩ => congr_arg₂ F9.mk
    (by change (0 : ZMod 3) * a - 0 * b = 0; ring)
    (by change (0 : ZMod 3) * b + 0 * a = 0; ring)
  mul_zero := fun ⟨a, b⟩ => congr_arg₂ F9.mk
    (by change a * (0 : ZMod 3) - b * 0 = 0; ring)
    (by change a * 0 + b * (0 : ZMod 3) = 0; ring)
  nsmul_zero := fun ⟨a, b⟩ => congr_arg₂ F9.mk (zero_nsmul a) (zero_nsmul b)
  nsmul_succ := fun n ⟨a, b⟩ => congr_arg₂ F9.mk (succ_nsmul a n) (succ_nsmul b n)
  zsmul_zero' := fun ⟨a, b⟩ => congr_arg₂ F9.mk (zero_zsmul a) (zero_zsmul b)
  zsmul_succ' := fun n ⟨a, b⟩ => congr_arg₂ F9.mk
    (by show ((↑n + 1 : ℤ)) • a = (↑n : ℤ) • a + a; rw [add_zsmul, one_zsmul])
    (by show ((↑n + 1 : ℤ)) • b = (↑n : ℤ) • b + b; rw [add_zsmul, one_zsmul])
  zsmul_neg' := fun n ⟨a, b⟩ => congr_arg₂ F9.mk
    (by show (Int.negSucc n) • a = -((↑(n + 1) : ℤ) • a); rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one])
    (by show (Int.negSucc n) • b = -((↑(n + 1) : ℤ) • b); rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one])

/-- Frobenius conjugation `a + b i ↦ a - b i` on `𝔽₉`. -/
def f9Conj (x : F9) : F9 := ⟨x.re, -x.im⟩

/-- Conjugate transpose of a `3 × 3` matrix over `𝔽₉`. -/
def f9CT (A : Matrix (Fin 3) (Fin 3) F9) : Matrix (Fin 3) (Fin 3) F9 :=
  (A.map f9Conj).transpose

/-- The special unitary group `SU(3, 3) ≤ GL(3, 𝔽₉)` (isomorphic to `PSU(3, 3)`). -/
def SU33 : Subgroup (Matrix.GeneralLinearGroup (Fin 3) F9) where
  carrier := { A | f9CT A.1 * A.1 = 1 ∧ A.1.det = 1 }
  one_mem' := by
    refine ⟨?_, Matrix.det_one⟩
    change f9CT 1 * 1 = 1
    rw [Matrix.mul_one]
    ext i j
    by_cases h : i = j
    · subst h; simp [f9CT, f9Conj]; rfl
    · simp [f9CT, f9Conj, h, Ne.symm h]; rfl
  mul_mem' := by
    have hmul_c : ∀ x y : F9, f9Conj (x * y) = f9Conj y * f9Conj x := by
      rintro ⟨a1, b1⟩ ⟨a2, b2⟩
      show F9.mk (a1 * a2 - b1 * b2) (-(a1 * b2 + b1 * a2)) =
           F9.mk (a2 * a1 - (-b2) * (-b1)) (a2 * (-b1) + (-b2) * a1)
      congr 1 <;> ring
    have hadd_c : ∀ x y : F9, f9Conj (x + y) = f9Conj x + f9Conj y := by
      rintro ⟨a1, b1⟩ ⟨a2, b2⟩
      show F9.mk (a1 + a2) (-(b1 + b2)) = F9.mk (a1 + a2) (-b1 + -b2)
      congr 1; ring
    have hCT_mul : ∀ A B : Matrix (Fin 3) (Fin 3) F9, f9CT (A * B) = f9CT B * f9CT A := by
      intro A B; ext i j
      simp only [f9CT, Matrix.transpose_apply, Matrix.map_apply, Matrix.mul_apply,
        Fin.sum_univ_three, hadd_c, hmul_c]
    intro A B hA hB
    refine ⟨?_, ?_⟩
    · change f9CT (A.1 * B.1) * (A.1 * B.1) = 1
      rw [hCT_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (f9CT A.1), hA.1, one_mul, hB.1]
    · change (A.1 * B.1).det = 1
      rw [Matrix.det_mul, hA.2, hB.2, mul_one]
  inv_mem' := by
    have hCT_invol : ∀ A : Matrix (Fin 3) (Fin 3) F9, f9CT (f9CT A) = A := by
      intro A; ext i j
      simp only [f9CT, Matrix.transpose_apply, Matrix.map_apply, f9Conj, neg_neg]
    intro A hA
    have h1 : (A⁻¹).1 * A.1 = 1 := by
      have := congr_arg Units.val (inv_mul_cancel A)
      exact this
    have h2 : A.1 * (A⁻¹).1 = 1 := by
      have := congr_arg Units.val (mul_inv_cancel A)
      exact this
    have hinv_eq : (A⁻¹).1 = f9CT A.1 := by
      calc (A⁻¹).1 = 1 * (A⁻¹).1 := (Matrix.one_mul _).symm
        _ = (f9CT A.1 * A.1) * (A⁻¹).1 := by rw [hA.1]
        _ = f9CT A.1 * (A.1 * (A⁻¹).1) := Matrix.mul_assoc _ _ _
        _ = f9CT A.1 * 1 := by rw [h2]
        _ = f9CT A.1 := Matrix.mul_one _
    refine ⟨?_, ?_⟩
    · rw [hinv_eq, hCT_invol, ← hinv_eq, h2]
    · have hdet : (A⁻¹).1.det * A.1.det = 1 := by
        rw [← Matrix.det_mul, h1, Matrix.det_one]
      rw [hA.2, mul_one] at hdet
      exact hdet

/-- The Cayley–Dickson octonion cross product on `ℂ⁷ = Im(𝕆_ℂ)`.
Oriented Fano triples: `(0,1,2), (0,3,4), (0,6,5), (1,3,5), (1,4,6), (2,3,6), (2,5,4)`. -/
def octCross (u v : Fin 7 → ℂ) : Fin 7 → ℂ
  | ⟨0, _⟩ => (u 1 * v 2 - u 2 * v 1) + (u 3 * v 4 - u 4 * v 3) + (u 6 * v 5 - u 5 * v 6)
  | ⟨1, _⟩ => (u 2 * v 0 - u 0 * v 2) + (u 3 * v 5 - u 5 * v 3) + (u 4 * v 6 - u 6 * v 4)
  | ⟨2, _⟩ => (u 0 * v 1 - u 1 * v 0) + (u 3 * v 6 - u 6 * v 3) + (u 5 * v 4 - u 4 * v 5)
  | ⟨3, _⟩ => (u 4 * v 0 - u 0 * v 4) + (u 5 * v 1 - u 1 * v 5) + (u 6 * v 2 - u 2 * v 6)
  | ⟨4, _⟩ => (u 0 * v 3 - u 3 * v 0) + (u 6 * v 1 - u 1 * v 6) + (u 2 * v 5 - u 5 * v 2)
  | ⟨5, _⟩ => (u 0 * v 6 - u 6 * v 0) + (u 1 * v 3 - u 3 * v 1) + (u 4 * v 2 - u 2 * v 4)
  | ⟨6, _⟩ => (u 5 * v 0 - u 0 * v 5) + (u 1 * v 4 - u 4 * v 1) + (u 2 * v 3 - u 3 * v 2)

/-- Membership in the exceptional complex Lie group `G₂(ℂ) = Aut(Im(𝕆_ℂ), ×)`. -/
def IsG2 (g : Matrix (Fin 7) (Fin 7) ℂ) : Prop :=
  IsUnit g ∧ ∀ u v : Fin 7 → ℂ, octCross (g.mulVec u) (g.mulVec v) = g.mulVec (octCross u v)

/-- The Lie algebra `𝔤₂(ℂ) = Der(Im(𝕆_ℂ), ×)` as a submodule of `M₇(ℂ)`. -/
def g2LieSubmodule : Submodule ℂ (Matrix (Fin 7) (Fin 7) ℂ) where
  carrier := { D | ∀ u v : Fin 7 → ℂ,
    D.mulVec (octCross u v) = octCross (D.mulVec u) v + octCross u (D.mulVec v) }
  zero_mem' := fun u v => by
    funext i; fin_cases i <;> simp [octCross]
  add_mem' := by
    intro A B hA hB u v
    rw [Matrix.add_mulVec, hA u v, hB u v, Matrix.add_mulVec, Matrix.add_mulVec]
    have hL : ∀ u₁ u₂ v : Fin 7 → ℂ, octCross (u₁ + u₂) v = octCross u₁ v + octCross u₂ v := by
      intro u₁ u₂ v; funext i; fin_cases i <;> simp [octCross] <;> ring
    have hR : ∀ u v₁ v₂ : Fin 7 → ℂ, octCross u (v₁ + v₂) = octCross u v₁ + octCross u v₂ := by
      intro u v₁ v₂; funext i; fin_cases i <;> simp [octCross] <;> ring
    rw [hL, hR]
    abel
  smul_mem' := by
    intro c A hA u v
    rw [Matrix.smul_mulVec, hA u v, Matrix.smul_mulVec, Matrix.smul_mulVec]
    have hL : ∀ c : ℂ, ∀ u v : Fin 7 → ℂ, octCross (c • u) v = c • octCross u v := by
      intro c u v; funext i; fin_cases i <;> simp [octCross] <;> ring
    have hR : ∀ c : ℂ, ∀ u v : Fin 7 → ℂ, octCross u (c • v) = c • octCross u v := by
      intro c u v; funext i; fin_cases i <;> simp [octCross] <;> ring
    rw [hL, hR, smul_add]

/-- The 8-dimensional maximal-rank Lie subalgebra `𝔰𝔩₃(ℂ) ⊆ 𝔤₂(ℂ)` stabilizing `e₀`. -/
def sl3LieSubmodule : Submodule ℂ (Matrix (Fin 7) (Fin 7) ℂ) where
  carrier := { D | D ∈ g2LieSubmodule ∧ D.mulVec (Pi.single 0 1) = 0 }
  zero_mem' := ⟨g2LieSubmodule.zero_mem, by funext i; simp⟩
  add_mem' := fun hA hB => ⟨g2LieSubmodule.add_mem hA.1 hB.1, by rw [Matrix.add_mulVec, hA.2, hB.2, add_zero]⟩
  smul_mem' := fun c _ hA => ⟨g2LieSubmodule.smul_mem c hA.1, by rw [Matrix.smul_mulVec, hA.2, smul_zero]⟩

/-- A subset `Γ ⊆ G₂(ℂ)` is Lie primitive (leaves no proper nonzero Lie subalgebra of `𝔤₂(ℂ)` invariant). -/
def IsLiePrimitive (Γ : Set (Matrix (Fin 7) (Fin 7) ℂ)) : Prop :=
  ∀ L : Submodule ℂ (Matrix (Fin 7) (Fin 7) ℂ),
    L ≤ g2LieSubmodule →
    (∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L) →
    (∀ g ∈ Γ, ∀ X ∈ L, g * X * g⁻¹ ∈ L) →
    L = ⊥ ∨ L = g2LieSubmodule

/-- A subset `Γ ⊆ M₇(ℂ)` acts irreducibly on `ℂ⁷`. -/
def IsIrreducibleOn (Γ : Set (Matrix (Fin 7) (Fin 7) ℂ)) : Prop :=
  ∀ W : Submodule ℂ (Fin 7 → ℂ),
    (∀ g ∈ Γ, ∀ v ∈ W, g.mulVec v ∈ W) →
    W = ⊥ ∨ W = ⊤

/-- Full resolution of MathOverflow 485778:
1. `dim_ℂ 𝔤₂ = 14`, `dim_ℂ 𝔰𝔩₃ = 8`, `𝔰𝔩₃` is a Lie subalgebra, and `Z(SU(3,3)) = 1`.
2. `PSU(3,3) ≅ SU(3,3)` embeds faithfully in `G₂(ℂ)` as an irreducible, Lie-primitive subgroup.
3. `GL(3,2)` has two non-conjugate faithful embeddings in `G₂(ℂ)`: an irreducible Lie-primitive
   embedding and a reducible non-Lie-primitive embedding inside `SL₃(ℂ)`. -/
theorem main :
    (Module.finrank ℂ g2LieSubmodule = 14 ∧
     Module.finrank ℂ sl3LieSubmodule = 8 ∧
     (∀ X ∈ sl3LieSubmodule, ∀ Y ∈ sl3LieSubmodule, X * Y - Y * X ∈ sl3LieSubmodule) ∧
     (∀ z : F9, z * f9Conj z = 1 → z ^ 3 = 1 → z = 1)) ∧
    (∃ φ : SU33 →* Matrix.GeneralLinearGroup (Fin 7) ℂ,
      Function.Injective φ ∧
      (∀ g, IsG2 (φ g).1) ∧
      IsIrreducibleOn (Set.range fun g => (φ g).1) ∧
      (∀ L : Submodule ℂ (Matrix (Fin 7) (Fin 7) ℂ),
        L ≤ g2LieSubmodule →
        (∀ g, ∀ X ∈ L, (φ g).1 * X * (φ g).1⁻¹ ∈ L) →
        L = ⊥ ∨ L = g2LieSubmodule) ∧
      IsLiePrimitive (Set.range fun g => (φ g).1)) ∧
    (∃ (φ_irr φ_red : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2) →* Matrix.GeneralLinearGroup (Fin 7) ℂ),
      Function.Injective φ_irr ∧
      (∀ g, IsG2 (φ_irr g).1) ∧
      IsIrreducibleOn (Set.range fun g => (φ_irr g).1) ∧
      IsLiePrimitive (Set.range fun g => (φ_irr g).1) ∧
      Function.Injective φ_red ∧
      (∀ g, IsG2 (φ_red g).1) ∧
      (∀ g, (φ_red g).1.mulVec (Pi.single 0 1) = Pi.single 0 1) ∧
      ¬ IsIrreducibleOn (Set.range fun g => (φ_red g).1) ∧
      ¬ IsLiePrimitive (Set.range fun g => (φ_red g).1) ∧
      ¬ (∃ h : Matrix.GeneralLinearGroup (Fin 7) ℂ, ∀ g, ∃ g', h * φ_irr g * h⁻¹ = φ_red g')) := by
  sorry

end OMA.S_mo_485778
