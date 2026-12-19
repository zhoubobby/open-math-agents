import OMAStatements.S_mo_489842
import Mathlib

namespace OMA.S_mo_489842

section Helpers

open scoped Matrix BigOperators

-- 1. Basic properties of diagBilin and adjMat

private lemma diagBilin_comm {K : Type*} [CommRing K] {n : ℕ} (a x y : Fin n → K) :
    diagBilin a x y = diagBilin a y x := by
  unfold diagBilin
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma diagBilin_add_left {K : Type*} [CommRing K] {n : ℕ} (a x₁ x₂ y : Fin n → K) :
    diagBilin a (x₁ + x₂) y = diagBilin a x₁ y + diagBilin a x₂ y := by
  unfold diagBilin
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]; ring

private lemma diagBilin_add_right {K : Type*} [CommRing K] {n : ℕ} (a x y₁ y₂ : Fin n → K) :
    diagBilin a x (y₁ + y₂) = diagBilin a x y₁ + diagBilin a x y₂ := by
  rw [diagBilin_comm, diagBilin_add_left, diagBilin_comm a y₁ x, diagBilin_comm a y₂ x]

private lemma diagBilin_smul_right {K : Type*} [CommRing K] {n : ℕ} (a : Fin n → K)
    (c : K) (x y : Fin n → K) :
    diagBilin a x (c • y) = c * diagBilin a x y := by
  unfold diagBilin
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma diagBilin_nondeg {K : Type*} [Field K] {n : ℕ} {a : Fin n → K}
    (ha : ∀ i, a i ≠ 0) {y : Fin n → K} (h : ∀ x, diagBilin a x y = 0) : y = 0 := by
  funext i
  have hi := h (Pi.single i 1)
  unfold diagBilin at hi
  rw [Finset.sum_eq_single i] at hi
  · simp only [Pi.single_eq_same, mul_one] at hi
    exact (mul_eq_zero.mp hi).resolve_left (ha i)
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi'
    exact absurd (Finset.mem_univ i) hi'

private lemma diagBilin_mulVec_adj {K : Type*} [Field K] {n : ℕ} {a : Fin n → K}
    (ha : ∀ i, a i ≠ 0) (X : Matrix (Fin n) (Fin n) K) (x y : Fin n → K) :
    diagBilin a (X.mulVec x) y = diagBilin a x ((adjMat a X).mulVec y) := by
  have h1 : ∀ v w : Fin n → K, diagBilin a v w = (Matrix.diagonal a |>.mulVec v) ⬝ᵥ w := by
    intro v w
    simp [diagBilin, dotProduct, Matrix.mulVec_diagonal, mul_assoc]
  rw [diagBilin_comm a (X.mulVec x) y, h1, h1]
  change (Matrix.diagonal a |>.mulVec y) ⬝ᵥ (X.mulVec x) =
    (Matrix.diagonal a |>.mulVec x) ⬝ᵥ ((adjMat a X).mulVec y)
  have hD : Matrix.diagonal a * adjMat a X = X.transpose * Matrix.diagonal a := by
    unfold adjMat
    have hDD : Matrix.diagonal a * Matrix.diagonal (fun i => (a i)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one using 2
      funext i; exact mul_inv_cancel₀ (ha i)
    calc Matrix.diagonal a * (Matrix.diagonal (fun i => (a i)⁻¹) * X.transpose * Matrix.diagonal a)
        = (Matrix.diagonal a * Matrix.diagonal (fun i => (a i)⁻¹)) * (X.transpose * Matrix.diagonal a) := by
          simp only [Matrix.mul_assoc]
      _ = X.transpose * Matrix.diagonal a := by rw [hDD, Matrix.one_mul]
  calc (Matrix.diagonal a |>.mulVec y) ⬝ᵥ (X.mulVec x)
      = (Matrix.diagonal a |>.mulVec y) ᵥ* X ⬝ᵥ x := Matrix.dotProduct_mulVec _ _ _
    _ = (X.transpose.mulVec (Matrix.diagonal a |>.mulVec y)) ⬝ᵥ x := by
        rw [Matrix.mulVec_transpose]
    _ = ((X.transpose * Matrix.diagonal a).mulVec y) ⬝ᵥ x := by rw [Matrix.mulVec_mulVec]
    _ = ((Matrix.diagonal a * adjMat a X).mulVec y) ⬝ᵥ x := by rw [hD]
    _ = (Matrix.diagonal a |>.mulVec ((adjMat a X).mulVec y)) ⬝ᵥ x := by rw [Matrix.mulVec_mulVec]
    _ = (Matrix.diagonal a |>.mulVec x) ⬝ᵥ ((adjMat a X).mulVec y) := by
        rw [← h1, ← h1, diagBilin_comm]

private lemma adjMat_invol {K : Type*} [Field K] {n : ℕ} {a : Fin n → K}
    (ha : ∀ i, a i ≠ 0) (X : Matrix (Fin n) (Fin n) K) :
    adjMat a (adjMat a X) = X := by
  have eval_single : ∀ (i j : Fin n) (M : Matrix (Fin n) (Fin n) K),
      diagBilin a (Pi.single i 1) (M.mulVec (Pi.single j 1)) = a i * M i j := by
    intro i j M
    unfold diagBilin
    rw [Finset.sum_eq_single i]
    · simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    · intro k _ hki; simp [Pi.single_eq_of_ne hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  ext i j
  have h3 : diagBilin a (Pi.single i 1) (X.mulVec (Pi.single j 1)) =
      diagBilin a (Pi.single i 1) ((adjMat a (adjMat a X)).mulVec (Pi.single j 1)) := by
    rw [diagBilin_comm a (Pi.single i 1) (X.mulVec _),
        diagBilin_comm a (Pi.single i 1) ((adjMat a (adjMat a X)).mulVec _)]
    calc diagBilin a (X.mulVec (Pi.single j 1)) (Pi.single i 1)
        = diagBilin a (Pi.single j 1) ((adjMat a X).mulVec (Pi.single i 1)) :=
          diagBilin_mulVec_adj ha X _ _
      _ = diagBilin a ((adjMat a X).mulVec (Pi.single i 1)) (Pi.single j 1) :=
          diagBilin_comm _ _ _
      _ = diagBilin a (Pi.single i 1) ((adjMat a (adjMat a X)).mulVec (Pi.single j 1)) :=
          diagBilin_mulVec_adj ha (adjMat a X) _ _
      _ = diagBilin a ((adjMat a (adjMat a X)).mulVec (Pi.single j 1)) (Pi.single i 1) :=
          diagBilin_comm _ _ _
  rw [eval_single, eval_single] at h3
  exact (mul_left_cancel₀ (ha i) h3).symm

private lemma adjMat_mul {K : Type*} [Field K] {n : ℕ} {a : Fin n → K}
    (ha : ∀ i, a i ≠ 0) (X Y : Matrix (Fin n) (Fin n) K) :
    adjMat a (X * Y) = adjMat a Y * adjMat a X := by
  unfold adjMat
  have hDD : Matrix.diagonal a * Matrix.diagonal (fun i => (a i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2
    funext i; exact mul_inv_cancel₀ (ha i)
  calc Matrix.diagonal (fun i => (a i)⁻¹) * (X * Y).transpose * Matrix.diagonal a
      = Matrix.diagonal (fun i => (a i)⁻¹) * (Y.transpose * X.transpose) * Matrix.diagonal a := by
        rw [Matrix.transpose_mul]
    _ = Matrix.diagonal (fun i => (a i)⁻¹) * Y.transpose *
          (Matrix.diagonal a * Matrix.diagonal (fun i => (a i)⁻¹)) * X.transpose * Matrix.diagonal a := by
        rw [hDD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (Matrix.diagonal (fun i => (a i)⁻¹) * Y.transpose * Matrix.diagonal a) *
          (Matrix.diagonal (fun i => (a i)⁻¹) * X.transpose * Matrix.diagonal a) := by
        simp only [Matrix.mul_assoc]

private lemma adjMat_one {K : Type*} [Field K] {n : ℕ} {a : Fin n → K}
    (ha : ∀ i, a i ≠ 0) : adjMat a 1 = 1 := by
  unfold adjMat
  rw [Matrix.transpose_one, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  funext i; exact inv_mul_cancel₀ (ha i)

private lemma adjMat_add {K : Type*} [Field K] {n : ℕ} (a : Fin n → K)
    (X Y : Matrix (Fin n) (Fin n) K) :
    adjMat a (X + Y) = adjMat a X + adjMat a Y := by
  unfold adjMat
  rw [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]

private lemma adjMat_smul {K : Type*} [Field K] {n : ℕ} (a : Fin n → K)
    (c : K) (X : Matrix (Fin n) (Fin n) K) :
    adjMat a (c • X) = c • adjMat a X := by
  unfold adjMat
  rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul]

private lemma isO_iff_adjMat_mul {K : Type*} [Field K] {n : ℕ} {a : Fin n → K}
    (ha : ∀ i, a i ≠ 0) (g : Matrix (Fin n) (Fin n) K) :
    IsO a g ↔ adjMat a g * g = 1 := by
  constructor
  · intro hg
    ext i j
    have h : ∀ x y, diagBilin a x ((adjMat a g * g).mulVec y) = diagBilin a x y := by
      intro x y
      rw [← Matrix.mulVec_mulVec, ← diagBilin_mulVec_adj ha g x (g.mulVec y)]
      exact hg x y
    have hsub : ∀ x, diagBilin a x ((adjMat a g * g).mulVec (Pi.single j 1) - Pi.single j 1) = 0 := by
      intro x
      have := h x (Pi.single j 1)
      rw [sub_eq_add_neg, ← neg_one_smul K (Pi.single j 1), diagBilin_add_right,
          diagBilin_smul_right, this]
      ring
    have heq := sub_eq_zero.mp (diagBilin_nondeg ha hsub)
    have hi := congr_fun heq i
    simpa [Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm] using hi
  · intro h x y
    rw [diagBilin_mulVec_adj ha g x (g.mulVec y), Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

private lemma isO_det_sq {K : Type*} [Field K] {n : ℕ} {a : Fin n → K}
    (ha : ∀ i, a i ≠ 0) {g : Matrix (Fin n) (Fin n) K} (hg : IsO a g) :
    g.det ^ 2 = 1 := by
  have h := (isO_iff_adjMat_mul ha g).mp hg
  have hd := congr_arg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at hd
  have hadj : (adjMat a g).det = g.det := by
    unfold adjMat
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
        Matrix.det_diagonal]
    have hprod : (∏ i : Fin n, (a i)⁻¹) * (∏ i : Fin n, a i) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => inv_mul_cancel₀ (ha i)
    calc (∏ i : Fin n, (a i)⁻¹) * g.det * (∏ i : Fin n, a i)
        = g.det * ((∏ i : Fin n, (a i)⁻¹) * (∏ i : Fin n, a i)) := by ring
      _ = g.det := by rw [hprod, mul_one]
  rw [hadj, ← sq] at hd
  exact hd

-- 2. Matrix equality from action on vectors

private lemma matrix_eq_of_mulVec_eq {K : Type*} [CommRing K] {n : ℕ}
    {M N : Matrix (Fin n) (Fin n) K} (h : ∀ v, M.mulVec v = N.mulVec v) : M = N := by
  ext i j
  have := congr_fun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

-- 3. Algebra trace invariance under K-algebra automorphisms

private lemma trace_algEquiv {K L : Type*} [Field K] [CommRing L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (x : L) :
    Algebra.trace K L (σ x) = Algebra.trace K L x := by
  rw [Algebra.trace_apply, Algebra.trace_apply]
  have h : Algebra.lmul K L (σ x) =
      σ.toLinearEquiv.toLinearMap.comp
        ((Algebra.lmul K L x).comp σ.symm.toLinearEquiv.toLinearMap) := by
    ext y
    change σ x * y = σ (x * σ.symm y)
    rw [map_mul, AlgEquiv.apply_symm_apply]
  rw [h]
  exact LinearMap.trace_conj' (Algebra.lmul K L x) σ.toLinearEquiv

-- 4. Determinant of commuting 2×2 block matrix [[A, D*B], [B, A]] = det(A^2 - D*B^2)

private lemma mat_map_mul {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {n : ℕ} (M N : Matrix (Fin n) (Fin n) R) :
    (M * N).map φ = M.map φ * N.map φ := by
  ext i j
  simp [Matrix.mul_apply, map_sum, map_mul]

private lemma mat_map_sub {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {n : ℕ} (M N : Matrix (Fin n) (Fin n) R) :
    (M - N).map φ = M.map φ - N.map φ := by
  ext i j
  simp [map_sub]

private lemma det_fromBlocks_sym_comm {K : Type*} [Field K] {m : ℕ}
    (A B D : Matrix (Fin m) (Fin m) K)
    (hAB : A * B = B * A) (hBD : B * D = D * B) :
    (Matrix.fromBlocks A (D * B) B A).det = (A * A - D * (B * B)).det := by
  let P := Polynomial K
  let F := RatFunc K
  let ιP : K →+* P := Polynomial.C
  let ιF : P →+* F := algebraMap P F
  let AP : Matrix (Fin m) (Fin m) P := Matrix.diagonal (fun _ => Polynomial.X) - (-A).map ιP
  let BP : Matrix (Fin m) (Fin m) P := B.map ιP
  let DP : Matrix (Fin m) (Fin m) P := D.map ιP
  have hAP_det_ne : AP.det ≠ 0 := by
    have hchar : AP.det = (-A).charpoly := by
      unfold Matrix.charpoly AP
      congr 1
    rw [hchar]
    exact (Matrix.charpoly_monic (-A)).ne_zero
  let AF : Matrix (Fin m) (Fin m) F := AP.map ιF
  let BF : Matrix (Fin m) (Fin m) F := BP.map ιF
  let DF : Matrix (Fin m) (Fin m) F := DP.map ιF
  have hAF_det_ne : AF.det ≠ 0 := by
    rw [show AF.det = ιF AP.det from (RingHom.map_det ιF AP).symm]
    exact (map_ne_zero_iff ιF (IsFractionRing.injective P F)).mpr hAP_det_ne
  letI : Invertible AF := Matrix.invertibleOfIsUnitDet AF (isUnit_iff_ne_zero.mpr hAF_det_ne)
  have hcomm_AB : AP * BP = BP * AP := by
    have h1 : (-A).map ιP * B.map ιP = B.map ιP * (-A).map ιP := by
      rw [← mat_map_mul, ← mat_map_mul]
      simp [hAB]
    have h2' : Matrix.diagonal (fun _ : Fin m => (Polynomial.X : P)) * BP =
        BP * Matrix.diagonal (fun _ : Fin m => (Polynomial.X : P)) := by
      ext i j
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
    change (Matrix.diagonal (fun _ : Fin m => (Polynomial.X : P)) - (-A).map ιP) * BP =
      BP * (Matrix.diagonal (fun _ : Fin m => (Polynomial.X : P)) - (-A).map ιP)
    rw [Matrix.sub_mul, Matrix.mul_sub, h2', h1]
  have hcomm_BD : BP * DP = DP * BP := by
    change B.map ιP * D.map ιP = D.map ιP * B.map ιP
    rw [← mat_map_mul, ← mat_map_mul, hBD]
  have hcomm_ABF : AF * BF = BF * AF := by
    change AP.map ιF * BP.map ιF = BP.map ιF * AP.map ιF
    rw [← mat_map_mul, ← mat_map_mul, hcomm_AB]
  have hcomm_BDF : BF * DF = DF * BF := by
    show (B.map ιP).map ιF * (D.map ιP).map ιF = (D.map ιP).map ιF * (B.map ιP).map ιF
    rw [← mat_map_mul, ← mat_map_mul, ← mat_map_mul, ← mat_map_mul, hBD]
  have hP_eq : (Matrix.fromBlocks AP (DP * BP) BP AP).det =
      (AP * AP - DP * (BP * BP)).det := by
    apply IsFractionRing.injective P F
    rw [RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply]
    have hblk : (Matrix.fromBlocks AP (DP * BP) BP AP).map ιF =
        Matrix.fromBlocks AF (DF * BF) BF AF := by
      ext i j
      cases i <;> cases j
      · rfl
      · exact congr_fun (congr_fun (mat_map_mul ιF DP BP) _) _
      · rfl
      · rfl
    rw [hblk, Matrix.det_fromBlocks₁₁ AF (DF * BF) BF AF, ← Matrix.det_mul]
    congr 1
    have hinv : AF * (BF * ⅟AF) = BF := by
      calc AF * (BF * ⅟AF)
          = (AF * BF) * ⅟AF := by rw [Matrix.mul_assoc]
        _ = (BF * AF) * ⅟AF := by rw [hcomm_ABF]
        _ = BF * (AF * ⅟AF) := by rw [Matrix.mul_assoc]
        _ = BF := by rw [mul_invOf_self, Matrix.mul_one]
    calc AF * (AF - BF * ⅟AF * (DF * BF))
        = AF * AF - AF * (BF * ⅟AF * (DF * BF)) := by rw [Matrix.mul_sub]
      _ = AF * AF - (AF * (BF * ⅟AF)) * (DF * BF) := by
          congr 1; simp only [Matrix.mul_assoc]
      _ = AF * AF - BF * (DF * BF) := by rw [hinv]
      _ = AF * AF - (BF * DF) * BF := by rw [Matrix.mul_assoc]
      _ = AF * AF - (DF * BF) * BF := by rw [hcomm_BDF]
      _ = AF * AF - DF * (BF * BF) := by rw [Matrix.mul_assoc]
      _ = (AP * AP - DP * (BP * BP)).map ιF := by
          rw [mat_map_sub, mat_map_mul, mat_map_mul, mat_map_mul]
  have hev := congr_arg (Polynomial.evalRingHom (0 : K)) hP_eq
  rw [RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at hev
  have hAP0 : AP.map (Polynomial.evalRingHom (0 : K)) = A := by
    ext i j
    rw [Matrix.map_apply, Polynomial.coe_evalRingHom]
    by_cases hij : i = j
    · subst hij
      have h1 : AP i i = Polynomial.X - -(Polynomial.C (A i i)) := by
        simp [AP, ιP]
      rw [h1, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_C]
      ring
    · have h1 : AP i j = 0 - -(Polynomial.C (A i j)) := by
        simp [AP, ιP, hij]
      rw [h1, Polynomial.eval_sub, Polynomial.eval_zero, Polynomial.eval_neg, Polynomial.eval_C]
      ring
  have hBP0 : BP.map (Polynomial.evalRingHom (0 : K)) = B := by
    ext i j; change Polynomial.eval 0 (Polynomial.C (B i j)) = B i j; simp
  have hDP0 : DP.map (Polynomial.evalRingHom (0 : K)) = D := by
    ext i j; change Polynomial.eval 0 (Polynomial.C (D i j)) = D i j; simp
  have hL : (Matrix.fromBlocks AP (DP * BP) BP AP).map (Polynomial.evalRingHom (0 : K)) =
      Matrix.fromBlocks A (D * B) B A := by
    ext i j
    cases i <;> cases j
    · exact congr_fun (congr_fun hAP0 _) _
    · change ((DP * BP).map (Polynomial.evalRingHom (0 : K))) _ _ = (D * B) _ _
      rw [mat_map_mul, hDP0, hBP0]
    · exact congr_fun (congr_fun hBP0 _) _
    · exact congr_fun (congr_fun hAP0 _) _
  have hR : (AP * AP - DP * (BP * BP)).map (Polynomial.evalRingHom (0 : K)) =
      A * A - D * (B * B) := by
    rw [mat_map_sub, mat_map_mul, mat_map_mul, mat_map_mul, hAP0, hBP0, hDP0]
  rw [hL, hR] at hev
  exact hev

-- 5. Decomposition L = FixedSub ⊕ SkewSub and det(lmul u) = 1 for u * σ u = 1

private def fixedSkewEquiv {K L : Type*} [Field K] [CommRing L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (hσ : ∀ x, σ (σ x) = x) (θ : Lˣ) (hθ : σ θ.1 = -θ.1) :
    FixedSub K L σ ≃ₗ[K] SkewSub K L σ := by
  have hθinv : σ (θ⁻¹ : Lˣ).1 = -(θ⁻¹ : Lˣ).1 := by
    have h1 : σ θ.1 * σ (θ⁻¹ : Lˣ).1 = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    rw [hθ] at h1
    calc σ (θ⁻¹ : Lˣ).1 = (θ⁻¹ : Lˣ).1 * (θ.1 * σ (θ⁻¹ : Lˣ).1) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (θ⁻¹ : Lˣ).1 * (-1) := by congr 1; linear_combination -h1
      _ = -(θ⁻¹ : Lˣ).1 := by ring
  exact {
    toFun := fun x => ⟨θ.1 * x.1, by
      have hx : σ x.1 = x.1 := by simpa [FixedSub, sub_eq_zero] using x.2
      simp only [SkewSub, LinearMap.mem_ker, LinearMap.add_apply, AlgEquiv.toLinearMap_apply,
        LinearMap.id_apply, map_mul, hθ, hx]; ring⟩
    invFun := fun y => ⟨(θ⁻¹ : Lˣ).1 * y.1, by
      have hy : σ y.1 = -y.1 := by simpa [SkewSub, add_eq_zero_iff_eq_neg] using y.2
      simp only [FixedSub, LinearMap.mem_ker, LinearMap.sub_apply, AlgEquiv.toLinearMap_apply,
        LinearMap.id_apply, map_mul, hθinv, hy]; ring⟩
    left_inv := fun x => Subtype.ext (by
      change (θ⁻¹ : Lˣ).1 * (θ.1 * x.1) = x.1
      rw [← mul_assoc, Units.inv_mul, one_mul])
    right_inv := fun y => Subtype.ext (by
      change θ.1 * ((θ⁻¹ : Lˣ).1 * y.1) = y.1
      rw [← mul_assoc, Units.mul_inv, one_mul])
    map_add' := fun x₁ x₂ => Subtype.ext (by change θ.1 * (x₁.1 + x₂.1) = θ.1 * x₁.1 + θ.1 * x₂.1; ring)
    map_smul' := fun c x => Subtype.ext (by
      change θ.1 * (c • x.1) = c • (θ.1 * x.1); exact mul_smul_comm c θ.1 x.1)
  }

private def prodFixedEquivL {K L : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [CommRing L] [Algebra K L] (σ : L ≃ₐ[K] L) (hσ : ∀ x, σ (σ x) = x)
    (θ : Lˣ) (hθ : σ θ.1 = -θ.1) :
    (FixedSub K L σ × FixedSub K L σ) ≃ₗ[K] L := by
  have hθinv : σ (θ⁻¹ : Lˣ).1 = -(θ⁻¹ : Lˣ).1 := by
    have h1 : σ θ.1 * σ (θ⁻¹ : Lˣ).1 = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    rw [hθ] at h1
    calc σ (θ⁻¹ : Lˣ).1 = (θ⁻¹ : Lˣ).1 * (θ.1 * σ (θ⁻¹ : Lˣ).1) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (θ⁻¹ : Lˣ).1 * (-1) := by congr 1; linear_combination -h1
      _ = -(θ⁻¹ : Lˣ).1 := by ring
  exact {
    toFun := fun p => p.1.1 + p.2.1 * θ.1
    invFun := fun z =>
      (⟨(2⁻¹ : K) • (z + σ z), by
          change σ ((2⁻¹ : K) • (z + σ z)) - (2⁻¹ : K) • (z + σ z) = 0
          rw [map_smul, map_add, hσ, add_comm (σ z) z, sub_self]⟩,
       ⟨(2⁻¹ : K) • ((z - σ z) * (θ⁻¹ : Lˣ).1), by
          change σ ((2⁻¹ : K) • ((z - σ z) * (θ⁻¹ : Lˣ).1)) -
            (2⁻¹ : K) • ((z - σ z) * (θ⁻¹ : Lˣ).1) = 0
          rw [map_smul, map_mul, map_sub, hσ, hθinv]
          have : (σ z - z) * -(θ⁻¹ : Lˣ).1 = (z - σ z) * (θ⁻¹ : Lˣ).1 := by ring
          rw [this, sub_self]⟩)
    left_inv := fun ⟨x, y⟩ => by
      have hx : σ x.1 = x.1 := by simpa [FixedSub, sub_eq_zero] using x.2
      have hy : σ y.1 = y.1 := by simpa [FixedSub, sub_eq_zero] using y.2
      apply Prod.ext <;> apply Subtype.ext
      · change (2⁻¹ : K) • ((x.1 + y.1 * θ.1) + σ (x.1 + y.1 * θ.1)) = x.1
        rw [map_add, map_mul, hx, hy, hθ]
        have : x.1 + y.1 * θ.1 + (x.1 + y.1 * -θ.1) = (2 : K) • x.1 := by rw [two_smul]; ring
        rw [this, smul_smul, inv_mul_cancel₀ h2, one_smul]
      · change (2⁻¹ : K) • (((x.1 + y.1 * θ.1) - σ (x.1 + y.1 * θ.1)) * (θ⁻¹ : Lˣ).1) = y.1
        rw [map_add, map_mul, hx, hy, hθ]
        have hsub : x.1 + y.1 * θ.1 - (x.1 + y.1 * -θ.1) = (2 : K) • (y.1 * θ.1) := by
          rw [two_smul]; ring
        rw [hsub, smul_mul_assoc, mul_assoc, Units.mul_inv, mul_one,
            smul_smul, inv_mul_cancel₀ h2, one_smul]
    right_inv := fun z => by
      change (2⁻¹ : K) • (z + σ z) + (2⁻¹ : K) • ((z - σ z) * (θ⁻¹ : Lˣ).1) * θ.1 = z
      rw [smul_mul_assoc, mul_assoc, Units.inv_mul, mul_one, ← smul_add]
      have : z + σ z + (z - σ z) = (2 : K) • z := by rw [two_smul]; ring
      rw [this, smul_smul, inv_mul_cancel₀ h2, one_smul]
    map_add' := fun p q => by
      change (p.1.1 + q.1.1) + (p.2.1 + q.2.1) * θ.1 =
        (p.1.1 + p.2.1 * θ.1) + (q.1.1 + q.2.1 * θ.1)
      ring
    map_smul' := fun c p => by
      change (c • p.1.1) + (c • p.2.1) * θ.1 = c • (p.1.1 + p.2.1 * θ.1)
      rw [smul_add, smul_mul_assoc]
  }

private lemma det_lmul_normOne {K L : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [CommRing L] [Algebra K L] [Module.Finite K L]
    (σ : L ≃ₐ[K] L) (hσ : ∀ x, σ (σ x) = x)
    (θ : Lˣ) (hθ : σ θ.1 = -θ.1)
    {u : L} (hu : u ∈ NormOne σ) :
    LinearMap.det (Algebra.lmul K L u) = 1 := by
  let Φ := prodFixedEquivL h2 σ hσ θ hθ
  haveI : Module.Finite K (FixedSub K L σ) := Module.Finite.of_surjective
    (LinearMap.fst K (FixedSub K L σ) (FixedSub K L σ) ∘ₗ Φ.symm.toLinearMap) (by
      intro x; exact ⟨Φ (x, 0), by simp⟩)
  let m := Module.finrank K (FixedSub K L σ)
  let b : Module.Basis (Fin m) K (FixedSub K L σ) := Module.finBasis K (FixedSub K L σ)
  let b₂ : Module.Basis (Fin m ⊕ Fin m) K (FixedSub K L σ × FixedSub K L σ) := b.prod b
  let bL : Module.Basis (Fin m ⊕ Fin m) K L := b₂.map Φ
  let u₀ : FixedSub K L σ := (Φ.symm u).1
  let u₁ : FixedSub K L σ := (Φ.symm u).2
  have hu_eq : u = u₀.1 + u₁.1 * θ.1 := (Φ.apply_symm_apply u).symm
  have hd_mem : θ.1 * θ.1 ∈ FixedSub K L σ := by
    simp only [FixedSub, LinearMap.mem_ker, LinearMap.sub_apply, AlgEquiv.toLinearMap_apply,
      LinearMap.id_apply, map_mul, hθ]; ring
  let d : FixedSub K L σ := ⟨θ.1 * θ.1, hd_mem⟩
  let mulF (w : FixedSub K L σ) : FixedSub K L σ →ₗ[K] FixedSub K L σ :=
    { toFun := fun x => ⟨w.1 * x.1, by
        have hw : σ w.1 = w.1 := by simpa [FixedSub, sub_eq_zero] using w.2
        have hx : σ x.1 = x.1 := by simpa [FixedSub, sub_eq_zero] using x.2
        simp [FixedSub, map_mul, hw, hx]⟩
      map_add' := fun x y => Subtype.ext (by change w.1 * (x.1 + y.1) = w.1 * x.1 + w.1 * y.1; ring)
      map_smul' := fun c x => Subtype.ext (by
        change w.1 * (c • x.1) = c • (w.1 * x.1); exact mul_smul_comm c w.1 x.1) }
  let A : Matrix (Fin m) (Fin m) K := LinearMap.toMatrix b b (mulF u₀)
  let B : Matrix (Fin m) (Fin m) K := LinearMap.toMatrix b b (mulF u₁)
  let D : Matrix (Fin m) (Fin m) K := LinearMap.toMatrix b b (mulF d)
  have hmulF_comm : ∀ w₁ w₂ : FixedSub K L σ,
      LinearMap.toMatrix b b (mulF w₁) * LinearMap.toMatrix b b (mulF w₂) =
      LinearMap.toMatrix b b (mulF w₂) * LinearMap.toMatrix b b (mulF w₁) := by
    intro w₁ w₂
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
    congr 1; ext x
    change w₁.1 * (w₂.1 * x.1) = w₂.1 * (w₁.1 * x.1); ring
  have hAB : A * B = B * A := hmulF_comm u₀ u₁
  have hBD : B * D = D * B := hmulF_comm u₁ d
  have hmat : LinearMap.toMatrix bL bL (Algebra.lmul K L u) =
      Matrix.fromBlocks A (D * B) B A := by
    ext i j
    have hact : ∀ p : FixedSub K L σ × FixedSub K L σ,
        Φ.symm (u * Φ p) =
          (mulF u₀ p.1 + mulF d (mulF u₁ p.2), mulF u₁ p.1 + mulF u₀ p.2) := by
      intro p
      apply Φ.injective
      rw [Φ.apply_symm_apply]
      change u * (p.1.1 + p.2.1 * θ.1) =
        (u₀.1 * p.1.1 + θ.1 * θ.1 * (u₁.1 * p.2.1)) + (u₁.1 * p.1.1 + u₀.1 * p.2.1) * θ.1
      rw [hu_eq]; ring
    rw [LinearMap.toMatrix_apply]
    cases j with
    | inl j' =>
      have hrepr : bL.repr (Algebra.lmul K L u (bL (Sum.inl j'))) =
          b₂.repr (mulF u₀ (b j'), mulF u₁ (b j')) := by
        change b₂.repr (Φ.symm (u * Φ (b₂ (Sum.inl j')))) = _
        have hb₂ : b₂ (Sum.inl j') = (b j', 0) := by simp [b₂, Module.Basis.prod_apply]
        rw [hb₂, hact]; simp
      rw [hrepr]
      cases i with
      | inl i' => simp [A, b₂, Module.Basis.prod_repr_inl, LinearMap.toMatrix_apply]
      | inr i' => simp [B, b₂, Module.Basis.prod_repr_inr, LinearMap.toMatrix_apply]
    | inr j' =>
      have hrepr : bL.repr (Algebra.lmul K L u (bL (Sum.inr j'))) =
          b₂.repr (mulF d (mulF u₁ (b j')), mulF u₀ (b j')) := by
        change b₂.repr (Φ.symm (u * Φ (b₂ (Sum.inr j')))) = _
        have hb₂ : b₂ (Sum.inr j') = (0, b j') := by simp [b₂, Module.Basis.prod_apply]
        rw [hb₂, hact]; simp
      rw [hrepr]
      cases i with
      | inl i' =>
        have hDB : D * B = LinearMap.toMatrix b b (mulF d ∘ₗ mulF u₁) :=
          (LinearMap.toMatrix_comp b b b (mulF d) (mulF u₁)).symm
        change (b₂.repr (mulF d (mulF u₁ (b j')), mulF u₀ (b j'))) (Sum.inl i') = (D * B) i' j'
        rw [hDB]
        simp [b₂, Module.Basis.prod_repr_inl, LinearMap.toMatrix_apply]
      | inr i' => simp [A, b₂, Module.Basis.prod_repr_inr, LinearMap.toMatrix_apply]
  rw [← LinearMap.det_toMatrix bL, hmat, det_fromBlocks_sym_comm A B D hAB hBD]
  have hu0 : σ u₀.1 = u₀.1 := by simpa [FixedSub, sub_eq_zero] using u₀.2
  have hu1 : σ u₁.1 = u₁.1 := by simpa [FixedSub, sub_eq_zero] using u₁.2
  have hnorm_eq : u₀.1 * u₀.1 - (θ.1 * θ.1) * (u₁.1 * u₁.1) = 1 := by
    have h1 : u * σ u = 1 := hu
    rw [hu_eq, map_add, map_mul, hu0, hu1, hθ] at h1
    linear_combination h1
  have hmat_one : A * A - D * (B * B) = 1 := by
    rw [show A * A = LinearMap.toMatrix b b (mulF u₀ ∘ₗ mulF u₀) from
          (LinearMap.toMatrix_comp b b b _ _).symm,
        show B * B = LinearMap.toMatrix b b (mulF u₁ ∘ₗ mulF u₁) from
          (LinearMap.toMatrix_comp b b b _ _).symm,
        show D * LinearMap.toMatrix b b (mulF u₁ ∘ₗ mulF u₁) =
          LinearMap.toMatrix b b (mulF d ∘ₗ (mulF u₁ ∘ₗ mulF u₁)) from
          (LinearMap.toMatrix_comp b b b _ _).symm,
        ← map_sub]
    have hlin : (mulF u₀ ∘ₗ mulF u₀) - (mulF d ∘ₗ (mulF u₁ ∘ₗ mulF u₁)) = LinearMap.id := by
      ext x
      change u₀.1 * (u₀.1 * x.1) - (θ.1 * θ.1) * (u₁.1 * (u₁.1 * x.1)) = x.1
      calc u₀.1 * (u₀.1 * x.1) - (θ.1 * θ.1) * (u₁.1 * (u₁.1 * x.1))
          = (u₀.1 * u₀.1 - (θ.1 * θ.1) * (u₁.1 * u₁.1)) * x.1 := by ring
        _ = x.1 := by rw [hnorm_eq, one_mul]
    rw [hlin, LinearMap.toMatrix_id]
  rw [hmat_one, Matrix.det_one]

private lemma finrank_skew_eq_half {K L : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [CommRing L] [Algebra K L] [Module.Finite K L]
    (σ : L ≃ₐ[K] L) (hσ : ∀ x, σ (σ x) = x) (θ : Lˣ) (hθ : σ θ.1 = -θ.1) :
    2 * Module.finrank K (SkewSub K L σ) = Module.finrank K L := by
  let Φ := prodFixedEquivL h2 σ hσ θ hθ
  let ψ := fixedSkewEquiv σ hσ θ hθ
  have h1 : Module.finrank K (FixedSub K L σ × FixedSub K L σ) = Module.finrank K L :=
    Φ.finrank_eq
  have h2' : Module.finrank K (FixedSub K L σ) = Module.finrank K (SkewSub K L σ) :=
    ψ.finrank_eq
  haveI : Module.Finite K (FixedSub K L σ) := Module.Finite.of_surjective
    (LinearMap.fst K (FixedSub K L σ) (FixedSub K L σ) ∘ₗ Φ.symm.toLinearMap) (by
      intro x; exact ⟨Φ (x, 0), by simp⟩)
  rw [Module.finrank_prod, h2'] at h1
  omega

-- 6. Part 4: concrete product of quadratic algebras (wrapped in a structure to avoid Pi.semiring clash)

private structure QProd (K : Type) (m : ℕ) where
  coords : Fin m → K × K

private abbrev qAdd {K : Type} [Add K] {m : ℕ} (f g : QProd K m) : QProd K m :=
  ⟨fun j => ((f.coords j).1 + (g.coords j).1, (f.coords j).2 + (g.coords j).2)⟩

private abbrev qZero {K : Type} [Zero K] {m : ℕ} : QProd K m :=
  ⟨fun _ => (0, 0)⟩

private abbrev qNeg {K : Type} [Neg K] {m : ℕ} (f : QProd K m) : QProd K m :=
  ⟨fun j => (-(f.coords j).1, -(f.coords j).2)⟩

private abbrev qSub {K : Type} [Sub K] {m : ℕ} (f g : QProd K m) : QProd K m :=
  ⟨fun j => ((f.coords j).1 - (g.coords j).1, (f.coords j).2 - (g.coords j).2)⟩

private abbrev qMul {K : Type} [CommRing K] {m : ℕ} (d : Fin m → K)
    (f g : QProd K m) : QProd K m :=
  ⟨fun j =>
    ((f.coords j).1 * (g.coords j).1 - d j * (f.coords j).2 * (g.coords j).2,
     (f.coords j).1 * (g.coords j).2 + (f.coords j).2 * (g.coords j).1)⟩

private abbrev qOne {K : Type} [Zero K] [One K] {m : ℕ} : QProd K m :=
  ⟨fun _ => (1, 0)⟩

private lemma qprod_ext {K : Type} {m : ℕ} {f g : QProd K m}
    (h1 : ∀ j, (f.coords j).1 = (g.coords j).1) (h2 : ∀ j, (f.coords j).2 = (g.coords j).2) :
    f = g := by
  cases f; cases g; congr 1; funext j; exact Prod.ext (h1 j) (h2 j)

private lemma quadProd_inst (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (m : ℕ)
    (d : Fin m → K) (hd : ∀ j, d j ≠ 0) (w : Fin m → K) (hw : ∀ j, w j ≠ 0) :
    ∃ (cr : CommRing (QProd K m)) (alg : Algebra K (QProd K m))
      (_ : @Module.Finite K (QProd K m) _ _ (@Algebra.toModule _ _ _ _ alg))
      (σ : @AlgEquiv K (QProd K m) (QProd K m) _ _ _ alg alg)
      (θ : @Units (QProd K m) cr.toMonoid)
      (lam : @Units (QProd K m) cr.toMonoid),
      (∀ f g j, (@HAdd.hAdd _ _ _ (@instHAdd _ cr.toAdd) f g).coords j =
        ((f.coords j).1 + (g.coords j).1, (f.coords j).2 + (g.coords j).2)) ∧
      (∀ k f j, (@HSMul.hSMul _ _ _ (@instHSMul _ _ alg.toSMul) k f).coords j =
        (k * (f.coords j).1, k * (f.coords j).2)) ∧
      (∀ x, σ (σ x) = x) ∧
      σ θ.1 = -θ.1 ∧
      σ lam.1 = lam.1 ∧
      (∀ x : QProd K m,
        (∀ y : QProd K m, @Algebra.trace K (QProd K m) _ _ alg (x * y) = 0) → x = 0) ∧
      (∀ x y : QProd K m,
        @Algebra.trace K (QProd K m) _ _ alg (lam.1 * σ x * y) =
          ∑ j : Fin m, w j * ((x.coords j).1 * (y.coords j).1 +
            d j * (x.coords j).2 * (y.coords j).2)) := by
  let cr : CommRing (QProd K m) := {
    add := qAdd
    zero := qZero
    neg := qNeg
    sub := qSub
    mul := qMul d
    one := qOne
    nsmul := fun n f => ⟨fun j => (n • (f.coords j).1, n • (f.coords j).2)⟩
    zsmul := fun z f => ⟨fun j => (z • (f.coords j).1, z • (f.coords j).2)⟩
    add_assoc := fun f g h => qprod_ext (fun j => add_assoc _ _ _) (fun j => add_assoc _ _ _)
    zero_add := fun f => qprod_ext (fun j => zero_add _) (fun j => zero_add _)
    add_zero := fun f => qprod_ext (fun j => add_zero _) (fun j => add_zero _)
    add_comm := fun f g => qprod_ext (fun j => add_comm _ _) (fun j => add_comm _ _)
    neg_add_cancel := fun f => qprod_ext (fun j => neg_add_cancel _) (fun j => neg_add_cancel _)
    sub_eq_add_neg := fun f g => qprod_ext (fun j => sub_eq_add_neg _ _) (fun j => sub_eq_add_neg _ _)
    mul_assoc := fun f g h => qprod_ext
      (fun j => by
        show ((f.coords j).1 * (g.coords j).1 - d j * (f.coords j).2 * (g.coords j).2) * (h.coords j).1 -
          d j * ((f.coords j).1 * (g.coords j).2 + (f.coords j).2 * (g.coords j).1) * (h.coords j).2 =
          (f.coords j).1 * ((g.coords j).1 * (h.coords j).1 - d j * (g.coords j).2 * (h.coords j).2) -
          d j * (f.coords j).2 * ((g.coords j).1 * (h.coords j).2 + (g.coords j).2 * (h.coords j).1)
        ring)
      (fun j => by
        show ((f.coords j).1 * (g.coords j).1 - d j * (f.coords j).2 * (g.coords j).2) * (h.coords j).2 +
          ((f.coords j).1 * (g.coords j).2 + (f.coords j).2 * (g.coords j).1) * (h.coords j).1 =
          (f.coords j).1 * ((g.coords j).1 * (h.coords j).2 + (g.coords j).2 * (h.coords j).1) +
          (f.coords j).2 * ((g.coords j).1 * (h.coords j).1 - d j * (g.coords j).2 * (h.coords j).2)
        ring)
    one_mul := fun f => qprod_ext
      (fun j => by show (1 : K) * (f.coords j).1 - d j * 0 * (f.coords j).2 = (f.coords j).1; ring)
      (fun j => by show (1 : K) * (f.coords j).2 + 0 * (f.coords j).1 = (f.coords j).2; ring)
    mul_one := fun f => qprod_ext
      (fun j => by show (f.coords j).1 * 1 - d j * (f.coords j).2 * 0 = (f.coords j).1; ring)
      (fun j => by show (f.coords j).1 * 0 + (f.coords j).2 * 1 = (f.coords j).2; ring)
    mul_comm := fun f g => qprod_ext
      (fun j => by
        show (f.coords j).1 * (g.coords j).1 - d j * (f.coords j).2 * (g.coords j).2 =
          (g.coords j).1 * (f.coords j).1 - d j * (g.coords j).2 * (f.coords j).2
        ring)
      (fun j => by
        show (f.coords j).1 * (g.coords j).2 + (f.coords j).2 * (g.coords j).1 =
          (g.coords j).1 * (f.coords j).2 + (g.coords j).2 * (f.coords j).1
        ring)
    left_distrib := fun f g h => qprod_ext
      (fun j => by
        show (f.coords j).1 * ((g.coords j).1 + (h.coords j).1) - d j * (f.coords j).2 * ((g.coords j).2 + (h.coords j).2) =
          ((f.coords j).1 * (g.coords j).1 - d j * (f.coords j).2 * (g.coords j).2) +
          ((f.coords j).1 * (h.coords j).1 - d j * (f.coords j).2 * (h.coords j).2)
        ring)
      (fun j => by
        show (f.coords j).1 * ((g.coords j).2 + (h.coords j).2) + (f.coords j).2 * ((g.coords j).1 + (h.coords j).1) =
          ((f.coords j).1 * (g.coords j).2 + (f.coords j).2 * (g.coords j).1) +
          ((f.coords j).1 * (h.coords j).2 + (f.coords j).2 * (h.coords j).1)
        ring)
    right_distrib := fun f g h => qprod_ext
      (fun j => by
        show ((f.coords j).1 + (g.coords j).1) * (h.coords j).1 - d j * ((f.coords j).2 + (g.coords j).2) * (h.coords j).2 =
          ((f.coords j).1 * (h.coords j).1 - d j * (f.coords j).2 * (h.coords j).2) +
          ((g.coords j).1 * (h.coords j).1 - d j * (g.coords j).2 * (h.coords j).2)
        ring)
      (fun j => by
        show ((f.coords j).1 + (g.coords j).1) * (h.coords j).2 + ((f.coords j).2 + (g.coords j).2) * (h.coords j).1 =
          ((f.coords j).1 * (h.coords j).2 + (f.coords j).2 * (h.coords j).1) +
          ((g.coords j).1 * (h.coords j).2 + (g.coords j).2 * (h.coords j).1)
        ring)
    zero_mul := fun f => qprod_ext
      (fun j => by show (0 : K) * (f.coords j).1 - d j * 0 * (f.coords j).2 = 0; ring)
      (fun j => by show (0 : K) * (f.coords j).2 + 0 * (f.coords j).1 = 0; ring)
    mul_zero := fun f => qprod_ext
      (fun j => by show (f.coords j).1 * 0 - d j * (f.coords j).2 * 0 = 0; ring)
      (fun j => by show (f.coords j).1 * 0 + (f.coords j).2 * 0 = 0; ring)
    nsmul_zero := fun f => qprod_ext (fun j => zero_nsmul _) (fun j => zero_nsmul _)
    nsmul_succ := fun n f => qprod_ext (fun j => succ_nsmul _ _) (fun j => succ_nsmul _ _)
    zsmul_zero' := fun f => qprod_ext (fun j => zero_zsmul _) (fun j => zero_zsmul _)
    zsmul_succ' := fun n f => qprod_ext
      (fun j => by show ((↑n + 1 : ℤ)) • (f.coords j).1 = (↑n : ℤ) • (f.coords j).1 + (f.coords j).1; rw [add_zsmul, one_zsmul])
      (fun j => by show ((↑n + 1 : ℤ)) • (f.coords j).2 = (↑n : ℤ) • (f.coords j).2 + (f.coords j).2; rw [add_zsmul, one_zsmul])
    zsmul_neg' := fun n f => qprod_ext
      (fun j => by show (Int.negSucc n) • (f.coords j).1 = -((↑(n + 1) : ℤ) • (f.coords j).1); rw [Int.negSucc_eq, neg_zsmul]; congr 1)
      (fun j => by show (Int.negSucc n) • (f.coords j).2 = -((↑(n + 1) : ℤ) • (f.coords j).2); rw [Int.negSucc_eq, neg_zsmul]; congr 1)
    npow := fun n f => Nat.rec qOne (fun _ acc => qMul d acc f) n
    npow_zero := fun _ => rfl
    npow_succ := fun _ _ => rfl
    natCast := fun n => ⟨fun _ => ((n : K), 0)⟩
    intCast := fun z => ⟨fun _ => ((z : K), 0)⟩
    natCast_zero := qprod_ext (fun _ => Nat.cast_zero) (fun _ => rfl)
    natCast_succ := fun n => qprod_ext (fun _ => Nat.cast_succ n) (fun _ => (add_zero 0).symm)
    intCast_ofNat := fun n => qprod_ext (fun _ => Int.cast_natCast n) (fun _ => rfl)
    intCast_negSucc := fun n => qprod_ext (fun _ => Int.cast_negSucc n) (fun _ => neg_zero.symm)
  }
  letI : CommRing (QProd K m) := cr
  let algMap' : K →+* QProd K m := {
    toFun := fun c => ⟨fun _ => (c, 0)⟩
    map_one' := rfl
    map_mul' := fun c₁ c₂ => qprod_ext (fun _ => by change c₁ * c₂ = c₁ * c₂ - d _ * 0 * 0; ring)
      (fun _ => by change (0 : K) = c₁ * 0 + 0 * c₂; ring)
    map_zero' := rfl
    map_add' := fun c₁ c₂ => qprod_ext (fun _ => rfl) (fun _ => (add_zero 0).symm)
  }
  let alg : Algebra K (QProd K m) := {
    algebraMap := algMap'
    smul := fun c f => ⟨fun j => (c * (f.coords j).1, c * (f.coords j).2)⟩
    commutes' := fun c f => mul_comm _ _
    smul_def' := fun c f => qprod_ext
      (fun j => by change c * (f.coords j).1 = c * (f.coords j).1 - d j * 0 * (f.coords j).2; ring)
      (fun j => by change c * (f.coords j).2 = c * (f.coords j).2 + 0 * (f.coords j).1; ring)
  }
  letI : Algebra K (QProd K m) := alg
  let eL (j : Fin m) : QProd K m := ⟨fun i => if i = j then (1, 0) else (0, 0)⟩
  let eR (j : Fin m) : QProd K m := ⟨fun i => if i = j then (0, 1) else (0, 0)⟩
  let bEquiv : QProd K m ≃ₗ[K] ((Fin m ⊕ Fin m) → K) := {
    toFun := fun f => Sum.elim (fun j => (f.coords j).1) (fun j => (f.coords j).2)
    invFun := fun g => ⟨fun j => (g (Sum.inl j), g (Sum.inr j))⟩
    left_inv := fun f => qprod_ext (fun _ => rfl) (fun _ => rfl)
    right_inv := fun g => by funext x; cases x <;> rfl
    map_add' := fun f g => by funext x; cases x <;> rfl
    map_smul' := fun c f => by funext x; cases x <;> rfl
  }
  let b : Module.Basis (Fin m ⊕ Fin m) K (QProd K m) :=
    (Pi.basisFun K (Fin m ⊕ Fin m)).map bEquiv.symm
  haveI : Module.Finite K (QProd K m) := Module.Finite.of_basis b
  have htrace : ∀ f : QProd K m,
      Algebra.trace K (QProd K m) f = ∑ j : Fin m, (2 : K) * (f.coords j).1 := by
    intro f
    rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace K b, Matrix.trace]
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hL : (LinearMap.toMatrix b b (Algebra.lmul K (QProd K m) f)) (Sum.inl j) (Sum.inl j) =
        (f.coords j).1 := by
      rw [LinearMap.toMatrix_apply]
      simp only [b, Module.Basis.map_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
        LinearEquiv.symm_symm, Pi.basisFun_repr, Pi.basisFun_apply]
      have hmul : ((Algebra.lmul K (QProd K m) f) (bEquiv.symm (Pi.single (Sum.inl j) 1))) =
          qMul d f (bEquiv.symm (Pi.single (Sum.inl j) 1)) := rfl
      rw [hmul]
      change ((qMul d f (bEquiv.symm (Pi.single (Sum.inl j) 1))).coords j).1 = (f.coords j).1
      simp [qMul, bEquiv]
    have hR : (LinearMap.toMatrix b b (Algebra.lmul K (QProd K m) f)) (Sum.inr j) (Sum.inr j) =
        (f.coords j).1 := by
      rw [LinearMap.toMatrix_apply]
      simp only [b, Module.Basis.map_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
        LinearEquiv.symm_symm, Pi.basisFun_repr, Pi.basisFun_apply]
      have hmul : ((Algebra.lmul K (QProd K m) f) (bEquiv.symm (Pi.single (Sum.inr j) 1))) =
          qMul d f (bEquiv.symm (Pi.single (Sum.inr j) 1)) := rfl
      rw [hmul]
      change ((qMul d f (bEquiv.symm (Pi.single (Sum.inr j) 1))).coords j).2 = (f.coords j).1
      simp [qMul, bEquiv]
    change Matrix.diag _ (Sum.inl j) + Matrix.diag _ (Sum.inr j) = _
    simp only [Matrix.diag_apply, hL, hR]; ring
  let σ : QProd K m ≃ₐ[K] QProd K m := {
    toFun := fun f => ⟨fun j => ((f.coords j).1, -(f.coords j).2)⟩
    invFun := fun f => ⟨fun j => ((f.coords j).1, -(f.coords j).2)⟩
    left_inv := fun f => qprod_ext (fun _ => rfl) (fun _ => neg_neg _)
    right_inv := fun f => qprod_ext (fun _ => rfl) (fun _ => neg_neg _)
    map_mul' := fun f g => qprod_ext
      (fun j => by
        show (f.coords j).1 * (g.coords j).1 - d j * (f.coords j).2 * (g.coords j).2 =
          (f.coords j).1 * (g.coords j).1 - d j * (-(f.coords j).2) * (-(g.coords j).2)
        ring)
      (fun j => by
        show -((f.coords j).1 * (g.coords j).2 + (f.coords j).2 * (g.coords j).1) =
          (f.coords j).1 * (-(g.coords j).2) + (-(f.coords j).2) * (g.coords j).1
        ring)
    map_add' := fun f g => qprod_ext (fun _ => rfl) (fun _ => neg_add _ _)
    commutes' := fun c => qprod_ext (fun _ => rfl) (fun _ => neg_zero)
  }
  let θ : (QProd K m)ˣ := {
    val := ⟨fun _ => (0, 1)⟩
    inv := ⟨fun j => (0, -(d j)⁻¹)⟩
    val_inv := qprod_ext
      (fun j => by change 0 * 0 - d j * 1 * -(d j)⁻¹ = 1; simp [mul_inv_cancel₀ (hd j)])
      (fun _ => by change 0 * -(d _)⁻¹ + 1 * 0 = 0; ring)
    inv_val := qprod_ext
      (fun j => by change 0 * 0 - d j * -(d j)⁻¹ * 1 = 1; simp [mul_inv_cancel₀ (hd j)])
      (fun _ => by change 0 * 1 + -(d _)⁻¹ * 0 = 0; ring)
  }
  let lam : (QProd K m)ˣ := {
    val := ⟨fun j => ((2 : K)⁻¹ * w j, 0)⟩
    inv := ⟨fun j => ((2 : K) * (w j)⁻¹, 0)⟩
    val_inv := qprod_ext
      (fun j => by change (2 : K)⁻¹ * w j * (2 * (w j)⁻¹) - d j * 0 * 0 = 1; field_simp [h2, hw j]; ring)
      (fun _ => by change (2 : K)⁻¹ * w _ * 0 + 0 * (2 * (w _)⁻¹) = 0; ring)
    inv_val := qprod_ext
      (fun j => by change 2 * (w j)⁻¹ * ((2 : K)⁻¹ * w j) - d j * 0 * 0 = 1; field_simp [h2, hw j]; ring)
      (fun _ => by change 2 * (w _)⁻¹ * 0 + 0 * ((2 : K)⁻¹ * w _) = 0; ring)
  }
  refine ⟨cr, alg, inferInstance, σ, θ, lam, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; exact qprod_ext (fun _ => rfl) (fun _ => neg_neg _)
  · exact qprod_ext (fun _ => neg_zero.symm) (fun _ => rfl)
  · exact qprod_ext (fun _ => rfl) (fun _ => neg_zero)
  · intro x hx
    refine qprod_ext (fun j => ?_) (fun j => ?_)
    · have hj := hx (eL j)
      rw [htrace, Finset.sum_eq_single j] at hj
      · have hval : ((x * eL j).coords j).1 = (x.coords j).1 := by
          change ((qMul d x (eL j)).coords j).1 = _; simp [qMul, eL]
        rw [hval] at hj
        exact (mul_eq_zero.mp hj).resolve_left h2
      · intro i _ hij
        have hval : ((x * eL j).coords i).1 = 0 := by
          change ((qMul d x (eL j)).coords i).1 = 0; simp [qMul, eL, hij]
        rw [hval, mul_zero]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    · have hj := hx (eR j)
      rw [htrace, Finset.sum_eq_single j] at hj
      · have hval : ((x * eR j).coords j).1 = -d j * (x.coords j).2 := by
          change ((qMul d x (eR j)).coords j).1 = _; simp [qMul, eR]
        rw [hval] at hj
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hj).resolve_left h2)).resolve_left
          (neg_ne_zero.mpr (hd j))
      · intro i _ hij
        have hval : ((x * eR j).coords i).1 = 0 := by
          change ((qMul d x (eR j)).coords i).1 = 0; simp [qMul, eR, hij]
        rw [hval, mul_zero]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
  · intro x y
    rw [htrace]
    refine Finset.sum_congr rfl fun j _ => ?_
    change 2 * (((2 : K)⁻¹ * w j * (x.coords j).1 - d j * 0 * -(x.coords j).2) * (y.coords j).1 -
      d j * ((2 : K)⁻¹ * w j * -(x.coords j).2 + 0 * (x.coords j).1) * (y.coords j).2) =
      w j * ((x.coords j).1 * (y.coords j).1 + d j * (x.coords j).2 * (y.coords j).2)
    field_simp [h2]; ring

end Helpers

theorem checkedAnswer : type_of% @OMA.S_mo_489842.main := by
  intro K _ h2 n hn a ha
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  -- Part 1: Even dimension
  · intro L _ _ _ σ hσ θ hθ lam hlam htr e he
    have hmulVec_emb : ∀ u x, (evenEmbed e u).mulVec (e x) = e (u * x) := by
      intro u x
      unfold evenEmbed
      rw [LinearMap.toMatrix'_mulVec]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      rfl
    have hmul_emb : ∀ u v, evenEmbed e u * evenEmbed e v = evenEmbed e (u * v) := by
      intro u v
      apply matrix_eq_of_mulVec_eq
      intro w
      obtain ⟨x, rfl⟩ := e.surjective w
      rw [← Matrix.mulVec_mulVec, hmulVec_emb, hmulVec_emb, hmulVec_emb, mul_assoc]
    have hnorm_isO : ∀ u ∈ NormOne σ, IsO a (evenEmbed e u) := by
      intro u hu x y
      obtain ⟨x', rfl⟩ := e.surjective x
      obtain ⟨y', rfl⟩ := e.surjective y
      rw [hmulVec_emb, hmulVec_emb, he, he]
      unfold traceBilin
      congr 1; rw [map_mul]
      have hu' : u * σ u = 1 := hu
      calc lam.1 * (σ u * σ x') * (u * y')
          = lam.1 * (u * σ u) * σ x' * y' := by ring
        _ = lam.1 * σ x' * y' := by rw [hu', mul_one]
    have hdet_one : ∀ u ∈ NormOne σ, (evenEmbed e u).det = 1 := by
      intro u hu
      unfold evenEmbed
      rw [LinearMap.det_toMatrix']
      let bL := Module.finBasis K L
      rw [← LinearMap.det_toMatrix (bL.map e), ← det_lmul_normOne h2 σ hσ θ hθ hu,
          ← LinearMap.det_toMatrix bL]
      congr 1; ext i j
      simp [LinearMap.toMatrix_apply]
    have hskew_half : Module.finrank K (SkewSub K L σ) = n / 2 := by
      have h1 := finrank_skew_eq_half h2 σ hσ θ hθ
      have h2' : Module.finrank K L = n := by rw [e.finrank_eq, Module.finrank_fin_fun]
      omega
    have hskew_adj : ∀ x ∈ SkewSub K L σ, IsSkewAdj a (evenEmbed e x) := by
      intro x hx v w
      have hxs : σ x = -x := by simpa [SkewSub, add_eq_zero_iff_eq_neg] using hx
      obtain ⟨v', rfl⟩ := e.surjective v
      obtain ⟨w', rfl⟩ := e.surjective w
      rw [hmulVec_emb, hmulVec_emb, he, he]
      unfold traceBilin
      rw [← map_add]
      have hzero : lam.1 * σ (x * v') * w' + lam.1 * σ v' * (x * w') = 0 := by
        rw [map_mul, hxs]; ring
      rw [hzero, map_zero]
    refine ⟨fun u hu => ⟨hdet_one u hu, hnorm_isO u hu⟩, hmul_emb, ?_, hskew_half, hskew_adj, ?_⟩
    -- Self-centralizing in O(a)
    · intro g hg hcomm
      let gL : L →ₗ[K] L := e.symm.toLinearMap.comp ((Matrix.toLin' g).comp e.toLinearMap)
      let u : L := gL 1
      have hgL_eq : ∀ x : L, gL x = u * x := by
        intro x
        have hc := congr_arg (fun M => M.mulVec (e 1)) (hcomm x)
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hmulVec_emb, mul_one] at hc
        have h1 : e.symm (g.mulVec (e x)) = x * e.symm (g.mulVec (e 1)) := by
          have := congr_arg e.symm hc
          have hr : (evenEmbed e x).mulVec (g.mulVec (e 1)) =
              e (x * e.symm (g.mulVec (e 1))) := by
            have := hmulVec_emb x (e.symm (g.mulVec (e 1)))
            simpa using this
          rw [hr, e.symm_apply_apply] at this
          exact this
        simpa [gL, u, mul_comm] using h1
      have hg_eq : g = evenEmbed e u := by
        apply matrix_eq_of_mulVec_eq
        intro w
        obtain ⟨x, rfl⟩ := e.surjective w
        rw [hmulVec_emb]
        have hx := congr_arg e (hgL_eq x)
        simpa [gL] using hx
      have hu_norm : u ∈ NormOne σ := by
        have htr0 : ∀ y : L, Algebra.trace K L ((lam.1 * (u * σ u - 1)) * y) = 0 := by
          intro y
          have h := hg (e 1) (e y)
          rw [hg_eq, hmulVec_emb, hmulVec_emb, he, he] at h
          unfold traceBilin at h
          have hdiff : Algebra.trace K L (lam.1 * σ (u * 1) * (u * y) - lam.1 * σ 1 * y) = 0 := by
            rw [map_sub, h, sub_self]
          convert hdiff using 2; simp [map_one]; ring
        have hmul0 := htr _ htr0
        have hsub0 : u * σ u - 1 = 0 := by
          calc u * σ u - 1 = (lam⁻¹ : Lˣ).1 * (lam.1 * (u * σ u - 1)) := by
                rw [← mul_assoc, Units.inv_mul, one_mul]
            _ = 0 := by rw [hmul0, mul_zero]
        exact sub_eq_zero.mp hsub0
      refine ⟨u, ⟨hu_norm, hg_eq⟩, ?_⟩
      rintro u' ⟨_, hgu'⟩
      have h2' : e (u' * 1) = e (u * 1) := by
        rw [← hmulVec_emb u' 1, ← hmulVec_emb u 1, ← hgu', hg_eq]
      simpa using e.injective h2'
    -- Self-centralizing in so(a)
    · intro X hX hcomm
      let XL : L →ₗ[K] L := e.symm.toLinearMap.comp ((Matrix.toLin' X).comp e.toLinearMap)
      let x₀ : L := XL 1
      have hXL_eq : ∀ y : L, XL y = x₀ * y := by
        intro y
        have hc := congr_arg (fun M => M.mulVec (e 1)) (hcomm y)
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hmulVec_emb, mul_one] at hc
        have := congr_arg e.symm hc
        have hr : (evenEmbed e y).mulVec (X.mulVec (e 1)) =
            e (y * e.symm (X.mulVec (e 1))) := by
          simpa using hmulVec_emb y (e.symm (X.mulVec (e 1)))
        rw [hr, e.symm_apply_apply] at this
        simpa [XL, x₀, mul_comm] using this
      have hX_eq : X = evenEmbed e x₀ := by
        apply matrix_eq_of_mulVec_eq
        intro w
        obtain ⟨y, rfl⟩ := e.surjective w
        rw [hmulVec_emb]
        have hy := congr_arg e (hXL_eq y)
        simpa [XL] using hy
      have hx₀_mem : x₀ ∈ SkewSub K L σ := by
        have htr0 : ∀ y : L, Algebra.trace K L ((lam.1 * (σ x₀ + x₀)) * y) = 0 := by
          intro y
          have h := hX (e 1) (e y)
          rw [hX_eq, hmulVec_emb, hmulVec_emb, he, he] at h
          unfold traceBilin at h
          rw [← map_add] at h
          convert h using 2; simp [map_one]; ring
        have hmul0 := htr _ htr0
        have hadd0 : σ x₀ + x₀ = 0 := by
          calc σ x₀ + x₀ = (lam⁻¹ : Lˣ).1 * (lam.1 * (σ x₀ + x₀)) := by
                rw [← mul_assoc, Units.inv_mul, one_mul]
            _ = 0 := by rw [hmul0, mul_zero]
        simpa [SkewSub] using hadd0
      refine ⟨x₀, ⟨hx₀_mem, hX_eq⟩, ?_⟩
      rintro x' ⟨_, hXx'⟩
      have h2' : e (x' * 1) = e (x₀ * 1) := by
        rw [← hmulVec_emb x' 1, ← hmulVec_emb x₀ 1, ← hXx', hX_eq]
      simpa using e.injective h2'
  -- Part 2: Odd dimension
  · intro L _ _ _ σ hσ θ hθ lam hlam htr c hc e he
    have hmulVec_emb : ∀ u r x s, (oddEmbed e u r).mulVec (e (x, s)) = e (u * x, r * s) := by
      intro u r x s
      unfold oddEmbed
      rw [LinearMap.toMatrix'_mulVec]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
        LinearMap.prodMap_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
      rfl
    have hnorm_isO : ∀ u ∈ NormOne σ, IsO a (oddEmbed e u 1) := by
      intro u hu v w
      obtain ⟨⟨x, r⟩, rfl⟩ := e.surjective v
      obtain ⟨⟨y, s⟩, rfl⟩ := e.surjective w
      rw [hmulVec_emb, hmulVec_emb, he, he]
      congr 1
      · unfold traceBilin; congr 1; rw [map_mul]
        have hu' : u * σ u = 1 := hu
        calc lam.1 * (σ u * σ x) * (u * y)
            = lam.1 * (u * σ u) * σ x * y := by ring
          _ = lam.1 * σ x * y := by rw [hu', mul_one]
      · ring
    have hdet_odd : ∀ u ∈ NormOne σ, ∀ r : K, (oddEmbed e u r).det = r := by
      intro u hu r
      unfold oddEmbed
      rw [LinearMap.det_toMatrix']
      have hconj : LinearMap.det
          ((e.toLinearMap.comp (LinearMap.prodMap (Algebra.lmul K L u) (r • LinearMap.id))).comp
            e.symm.toLinearMap) =
          LinearMap.det (LinearMap.prodMap (Algebra.lmul K L u) (r • LinearMap.id : K →ₗ[K] K)) := by
        let bLK := Module.finBasis K (L × K)
        rw [← LinearMap.det_toMatrix (bLK.map e), ← LinearMap.det_toMatrix bLK]
        congr 1; ext i j
        simp [LinearMap.toMatrix_apply]
      rw [hconj]
      have hprod_det :
          LinearMap.det (LinearMap.prodMap (Algebra.lmul K L u) (r • LinearMap.id : K →ₗ[K] K)) =
          LinearMap.det (Algebra.lmul K L u) * LinearMap.det (r • LinearMap.id : K →ₗ[K] K) := by
        let bL := Module.finBasis K L
        let bK := Module.Basis.singleton Unit K
        rw [← LinearMap.det_toMatrix (bL.prod bK),
            ← LinearMap.det_toMatrix bL,
            ← LinearMap.det_toMatrix bK]
        have hblk : LinearMap.toMatrix (bL.prod bK) (bL.prod bK)
            (LinearMap.prodMap (Algebra.lmul K L u) (r • LinearMap.id)) =
            Matrix.fromBlocks (LinearMap.toMatrix bL bL (Algebra.lmul K L u)) 0 0
              (LinearMap.toMatrix bK bK (r • LinearMap.id)) := by
          ext i j
          cases i <;> cases j
          · simp [Module.Basis.prod_apply, Module.Basis.prod_repr_inl, LinearMap.toMatrix_apply,
              Matrix.fromBlocks_apply₁₁]
          · simp [Module.Basis.prod_apply, Module.Basis.prod_repr_inl, LinearMap.toMatrix_apply,
              Matrix.fromBlocks_apply₁₂]
          · simp [Module.Basis.prod_apply, Module.Basis.prod_repr_inr, LinearMap.toMatrix_apply,
              Matrix.fromBlocks_apply₂₁]
          · simp [Module.Basis.prod_apply, Module.Basis.prod_repr_inr, LinearMap.toMatrix_apply,
              Matrix.fromBlocks_apply₂₂, bK, Module.Basis.singleton_apply]
            have : ∀ u v : Unit, (Module.Basis.singleton Unit K).toMatrix 1 u v = 1 := by
              intro u v; cases u; cases v
              simp [Module.Basis.toMatrix_apply]
            rw [this, mul_one]
        rw [hblk, Matrix.det_fromBlocks_zero₁₂]
      rw [hprod_det, det_lmul_normOne h2 σ hσ θ hθ hu, one_mul]
      simp [LinearMap.det_smul]
    have hskew_half : Module.finrank K (SkewSub K L σ) = n / 2 := by
      have h1 := finrank_skew_eq_half h2 σ hσ θ hθ
      have h2' : Module.finrank K L + 1 = n := by
        have := e.finrank_eq
        rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun] at this
        exact this
      omega
    have hskew_adj : ∀ x ∈ SkewSub K L σ, IsSkewAdj a (oddEmbed e x 0) := by
      intro x hx v w
      have hxs : σ x = -x := by simpa [SkewSub, add_eq_zero_iff_eq_neg] using hx
      obtain ⟨⟨v', r⟩, rfl⟩ := e.surjective v
      obtain ⟨⟨w', s⟩, rfl⟩ := e.surjective w
      rw [hmulVec_emb, hmulVec_emb, he, he]
      simp only [zero_mul, mul_zero, add_zero]
      unfold traceBilin
      rw [← map_add]
      have hzero : lam.1 * σ (x * v') * w' + lam.1 * σ v' * (x * w') = 0 := by
        rw [map_mul, hxs]; ring
      rw [hzero, map_zero]
    have hcomm_split : ∀ (M : Matrix (Fin n) (Fin n) K),
        (∀ x : L, M * oddEmbed e x 0 = oddEmbed e x 0 * M) →
        ∃ (u : L) (ε : K), M = oddEmbed e u ε := by
      intro M hcomm
      let ML : (L × K) →ₗ[K] (L × K) :=
        e.symm.toLinearMap.comp ((Matrix.toLin' M).comp e.toLinearMap)
      have hM_comm : ∀ x : L, ∀ p : L × K,
          ML (x * p.1, 0) = (x * (ML p).1, 0) := by
        intro x p
        have hc := congr_arg (fun T => T.mulVec (e p)) (hcomm x)
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hmulVec_emb, zero_mul] at hc
        have hr : (oddEmbed e x 0).mulVec (M.mulVec (e p)) =
            e (x * (ML p).1, 0) := by
          have := hmulVec_emb x 0 (ML p).1 (ML p).2
          have hMLp : e (ML p) = M.mulVec (e p) := by simp [ML]
          rw [zero_mul, hMLp] at this
          exact this
        rw [hr] at hc
        exact e.injective (by simpa [ML] using hc)
      let u : L := (ML (1, 0)).1
      let ε : K := (ML (0, 1)).2
      have hML_1 : ∀ x : L, ML (x, 0) = (u * x, 0) := by
        intro x; simpa [u, mul_comm] using hM_comm x (1, 0)
      have hML_0 : ML (0, 1) = (0, ε) := by
        have h := hM_comm 1 (0, 1)
        simp only [mul_zero, one_mul] at h
        have hfst : (ML (0, 1)).1 = 0 := by
          have := congr_arg Prod.fst h
          have hz : (ML (0, 0)).1 = 0 := by
            change (ML (0 : L × K)).1 = 0
            rw [map_zero]; rfl
          exact this.symm.trans hz
        exact Prod.ext hfst rfl
      refine ⟨u, ε, ?_⟩
      apply matrix_eq_of_mulVec_eq
      intro v
      obtain ⟨⟨x, r⟩, rfl⟩ := e.surjective v
      rw [hmulVec_emb]
      have hsplit : (x, r) = (x, 0) + r • (0, (1 : K)) := by ext <;> simp
      have hact : ML (x, r) = (u * x, ε * r) := by
        rw [hsplit, map_add, map_smul, hML_1, hML_0]
        ext <;> simp [mul_comm]
      simpa [ML] using congr_arg e hact
    refine ⟨fun u hu => ⟨hdet_odd u hu 1, hnorm_isO u hu⟩, ?_, hskew_half, hskew_adj, ?_, ?_⟩
    -- Self-centralizing in SO(a)
    · intro g ⟨hdet, hg⟩ hcomm
      obtain ⟨u, ε, hgeq⟩ := hcomm_split g hcomm
      have hu_norm : u ∈ NormOne σ := by
        have htr0 : ∀ y : L, Algebra.trace K L ((lam.1 * (u * σ u - 1)) * y) = 0 := by
          intro y
          have h := hg (e (1, 0)) (e (y, 0))
          rw [hgeq, hmulVec_emb, hmulVec_emb, he, he] at h
          simp only [mul_zero, add_zero] at h
          unfold traceBilin at h
          have hdiff : Algebra.trace K L (lam.1 * σ (u * 1) * (u * y) - lam.1 * σ 1 * y) = 0 := by
            rw [map_sub, h, sub_self]
          convert hdiff using 2; simp [map_one]; ring
        have hmul0 := htr _ htr0
        have hsub0 : u * σ u - 1 = 0 := by
          calc u * σ u - 1 = (lam⁻¹ : Lˣ).1 * (lam.1 * (u * σ u - 1)) := by
                rw [← mul_assoc, Units.inv_mul, one_mul]
            _ = 0 := by rw [hmul0, mul_zero]
        exact sub_eq_zero.mp hsub0
      have hε : ε = 1 := by
        rw [hgeq, hdet_odd u hu_norm ε] at hdet
        exact hdet
      rw [hε] at hgeq
      refine ⟨u, ⟨hu_norm, hgeq⟩, ?_⟩
      rintro u' ⟨_, heq⟩
      have h2' := congr_arg (fun M => M.mulVec (e (1, 0))) (heq.symm.trans hgeq)
      simp only [hmulVec_emb, mul_one, mul_zero] at h2'
      exact congr_arg Prod.fst (e.injective h2')
    -- Self-centralizing in so(a)
    · intro X hX hcomm
      obtain ⟨x₀, ε, hXeq⟩ := hcomm_split X hcomm
      have hε : ε = 0 := by
        have h := hX (e (0, 1)) (e (0, 1))
        rw [hXeq, hmulVec_emb, he, he] at h
        simp only [mul_zero, traceBilin, map_zero, zero_mul, zero_add, add_zero, mul_one] at h
        have h2c : (2 : K) * c * ε = 0 := by linear_combination h
        exact (mul_eq_zero.mp h2c).resolve_left (mul_ne_zero h2 hc)
      rw [hε] at hXeq
      have hx₀_mem : x₀ ∈ SkewSub K L σ := by
        have htr0 : ∀ y : L, Algebra.trace K L ((lam.1 * (σ x₀ + x₀)) * y) = 0 := by
          intro y
          have h := hX (e (1, 0)) (e (y, 0))
          rw [hXeq, hmulVec_emb, hmulVec_emb, he, he] at h
          simp only [mul_zero, add_zero] at h
          unfold traceBilin at h
          rw [← map_add] at h
          convert h using 2; simp [map_one]; ring
        have hmul0 := htr _ htr0
        have hadd0 : σ x₀ + x₀ = 0 := by
          calc σ x₀ + x₀ = (lam⁻¹ : Lˣ).1 * (lam.1 * (σ x₀ + x₀)) := by
                rw [← mul_assoc, Units.inv_mul, one_mul]
            _ = 0 := by rw [hmul0, mul_zero]
        simpa [SkewSub] using hadd0
      refine ⟨x₀, ⟨hx₀_mem, hXeq⟩, ?_⟩
      rintro x' ⟨_, heq⟩
      have h2' := congr_arg (fun M => M.mulVec (e (1, 0))) (heq.symm.trans hXeq)
      simp only [hmulVec_emb, mul_one, mul_zero] at h2'
      exact congr_arg Prod.fst (e.injective h2')
    -- O/SO conjugacy collapse in odd dimension
    · intro h hh
      have hsq := isO_det_sq ha hh
      rcases sq_eq_one_iff.mp hsq with hd1 | hdm1
      · exact ⟨h, ⟨hd1, hh⟩, fun _ _ => rfl⟩
      · let s : Matrix (Fin n) (Fin n) K := oddEmbed e 1 (-1)
        have hs_sq : s * s = 1 := by
          apply matrix_eq_of_mulVec_eq
          intro v
          obtain ⟨⟨x, r⟩, rfl⟩ := e.surjective v
          rw [← Matrix.mulVec_mulVec]
          simp [s, hmulVec_emb]
        have hs_inv : s⁻¹ = s := Matrix.inv_eq_right_inv hs_sq
        have hs_isO : IsO a s := by
          intro v w
          obtain ⟨⟨x, r⟩, rfl⟩ := e.surjective v
          obtain ⟨⟨y, s'⟩, rfl⟩ := e.surjective w
          simp only [s, hmulVec_emb, one_mul, he]; ring
        have hs_comm : ∀ x r, s * oddEmbed e x r = oddEmbed e x r * s := by
          intro x r
          apply matrix_eq_of_mulVec_eq
          intro v
          obtain ⟨⟨y, t⟩, rfl⟩ := e.surjective v
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          simp only [s, hmulVec_emb, one_mul]; congr 1; ext <;> ring
        have h'det : (h * s).det = 1 := by
          rw [Matrix.det_mul, hdm1, hdet_odd 1 (by simp [NormOne]) (-1)]; ring
        have h'isO : IsO a (h * s) := by
          intro v w
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hh, hs_isO]
        refine ⟨h * s, ⟨h'det, h'isO⟩, ?_⟩
        intro x r
        rw [Matrix.mul_inv_rev, hs_inv]
        calc h * s * oddEmbed e x r * (s * h⁻¹)
            = h * (s * oddEmbed e x r * s) * h⁻¹ := by simp [Matrix.mul_assoc]
          _ = h * (oddEmbed e x r * (s * s)) * h⁻¹ := by rw [hs_comm]; simp [Matrix.mul_assoc]
          _ = h * oddEmbed e x r * h⁻¹ := by rw [hs_sq, Matrix.mul_one]
  -- Part 3: Converse
  · intro A hcomm hadj htr v₀ hbij
    letI : CommRing A := {
      (inferInstance : Ring A) with
      mul_comm := fun X Y => Subtype.ext (hcomm X.1 X.2 Y.1 Y.2)
    }
    have htr_eq : ∀ Z : A,
        LinearMap.trace K A (Algebra.lmul K A Z) = Algebra.trace K A Z :=
      fun Z => rfl
    let trMap : A →ₗ[K] Module.Dual K A :=
      { toFun := fun X =>
          { toFun := fun Y => Algebra.trace K A (X * Y)
            map_add' := fun Y₁ Y₂ => by rw [mul_add, map_add]
            map_smul' := fun c Y => by simp [mul_smul_comm] }
        map_add' := fun X₁ X₂ => by ext Y; simp [add_mul]
        map_smul' := fun c X => by ext Y; simp [smul_mul_assoc] }
    have htr_inj : Function.Injective trMap := by
      rw [injective_iff_map_eq_zero]
      intro X hX
      exact htr X fun Y => by
        rw [htr_eq]
        simpa [trMap] using LinearMap.congr_fun hX Y
    have htr_surj : Function.Surjective trMap := by
      have hrank : Module.finrank K A = Module.finrank K (Module.Dual K A) :=
        Subspace.dual_finrank_eq.symm
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp htr_inj
    let φ : Module.Dual K A :=
      { toFun := fun Z => diagBilin a v₀ (Z.1.mulVec v₀)
        map_add' := fun Z₁ Z₂ => by
          change diagBilin a v₀ ((Z₁.1 + Z₂.1).mulVec v₀) = _
          rw [Matrix.add_mulVec, diagBilin_add_right]
        map_smul' := fun c Z => by
          change diagBilin a v₀ ((c • Z.1).mulVec v₀) = c * _
          rw [Matrix.smul_mulVec, diagBilin_smul_right] }
    obtain ⟨lam, hlam_eq⟩ := htr_surj φ
    have hlam_val : ∀ Z : A, Algebra.trace K A (lam * Z) = diagBilin a v₀ (Z.1.mulVec v₀) :=
      fun Z => by simpa [trMap, φ] using LinearMap.congr_fun hlam_eq Z
    let σA : A ≃ₐ[K] A := {
      toFun := fun X => ⟨adjMat a X.1, hadj X.1 X.2⟩
      invFun := fun X => ⟨adjMat a X.1, hadj X.1 X.2⟩
      left_inv := fun X => Subtype.ext (adjMat_invol ha X.1)
      right_inv := fun X => Subtype.ext (adjMat_invol ha X.1)
      map_mul' := fun X Y => Subtype.ext (by
        change adjMat a (X.1 * Y.1) = adjMat a X.1 * adjMat a Y.1
        rw [adjMat_mul ha, hcomm _ (hadj Y.1 Y.2) _ (hadj X.1 X.2)])
      map_add' := fun X Y => Subtype.ext (adjMat_add a X.1 Y.1)
      commutes' := fun c => Subtype.ext (by
        change adjMat a (algebraMap K (Matrix (Fin n) (Fin n) K) c) =
          algebraMap K (Matrix (Fin n) (Fin n) K) c
        rw [Algebra.algebraMap_eq_smul_one, adjMat_smul, adjMat_one ha])
    }
    have hlam_sym : adjMat a lam.1 = lam.1 := by
      have hdiff := htr (σA lam - lam) fun Z => by
        rw [htr_eq, sub_mul, map_sub]
        have h1 : Algebra.trace K A (σA lam * Z) = Algebra.trace K A (lam * σA Z) := by
          rw [← trace_algEquiv σA (σA lam * Z), map_mul]
          have : σA (σA lam) = lam := Subtype.ext (adjMat_invol ha lam.1)
          rw [this]
        rw [h1, hlam_val, hlam_val]
        change diagBilin a v₀ ((adjMat a Z.1).mulVec v₀) - diagBilin a v₀ (Z.1.mulVec v₀) = 0
        rw [← diagBilin_mulVec_adj ha Z.1 v₀ v₀, diagBilin_comm a (Z.1.mulVec v₀) v₀, sub_self]
      exact congr_arg Subtype.val (sub_eq_zero.mp hdiff)
    have hbilin : ∀ X Y : A, diagBilin a (X.1.mulVec v₀) (Y.1.mulVec v₀) =
        LinearMap.trace K A (Algebra.lmul K A (lam * ⟨adjMat a X.1, hadj X.1 X.2⟩ * Y)) := by
      intro X Y
      rw [htr_eq, diagBilin_mulVec_adj ha X.1 v₀ (Y.1.mulVec v₀), Matrix.mulVec_mulVec]
      have hZ := hlam_val (⟨adjMat a X.1, hadj X.1 X.2⟩ * Y)
      rw [← mul_assoc] at hZ
      exact hZ.symm
    have hlam_unit : IsUnit lam := by
      have hlin_inj : Function.Injective (Algebra.lmul K A lam) := by
        rw [injective_iff_map_eq_zero]
        intro Z hZ
        have h0 : ∀ w : Fin n → K, diagBilin a w (Z.1.mulVec v₀) = 0 := by
          intro w
          obtain ⟨X, rfl⟩ := hbij.2 w
          rw [hbilin X Z, htr_eq]
          have : lam * ⟨adjMat a X.1, hadj X.1 X.2⟩ * Z =
              ⟨adjMat a X.1, hadj X.1 X.2⟩ * (lam * Z) := by
            apply Subtype.ext
            change lam.1 * adjMat a X.1 * Z.1 = adjMat a X.1 * (lam.1 * Z.1)
            rw [← mul_assoc, hcomm lam.1 lam.2 (adjMat a X.1) (hadj X.1 X.2), mul_assoc]
          rw [this, show lam * Z = 0 from hZ, mul_zero, map_zero]
        have hZv0 : Z.1.mulVec v₀ = 0 := diagBilin_nondeg ha h0
        exact hbij.1 (by simpa using hZv0)
      have hlin_surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hlin_inj
      obtain ⟨w, hw⟩ := hlin_surj 1
      exact ⟨⟨lam, w, hw, by rw [mul_comm]; exact hw⟩, rfl⟩
    refine ⟨⟨lam, ⟨hlam_sym, hlam_unit, hbilin⟩, ?_⟩, ?_⟩
    · rintro lam' ⟨_, _, hbilin'⟩
      have hdiff := htr (lam' - lam) fun Y => by
        rw [htr_eq, sub_mul, map_sub]
        have h1 := hbilin' 1 Y
        have h2' := hbilin 1 Y
        rw [htr_eq] at h1 h2'
        have h1' : diagBilin a v₀ (Y.1.mulVec v₀) = Algebra.trace K A (lam' * Y) := by
          have h1a : (⟨adjMat a (1 : A).1, hadj (1 : A).1 (1 : A).2⟩ : A) = 1 :=
            Subtype.ext (adjMat_one ha)
          have h1b : (1 : A).1.mulVec v₀ = v₀ := Matrix.one_mulVec v₀
          rw [h1a, h1b, mul_one] at h1
          exact h1
        have h2'' : diagBilin a v₀ (Y.1.mulVec v₀) = Algebra.trace K A (lam * Y) := by
          have h1a : (⟨adjMat a (1 : A).1, hadj (1 : A).1 (1 : A).2⟩ : A) = 1 :=
            Subtype.ext (adjMat_one ha)
          have h1b : (1 : A).1.mulVec v₀ = v₀ := Matrix.one_mulVec v₀
          rw [h1a, h1b, mul_one] at h2'
          exact h2'
        rw [← h1', ← h2'', sub_self]
      exact sub_eq_zero.mp hdiff
    · intro g
      constructor
      · rintro ⟨hgO, hgc⟩
        obtain ⟨u, hu⟩ := hbij.2 (g.mulVec v₀)
        have hgu : g = u.1 := by
          apply matrix_eq_of_mulVec_eq
          intro w
          obtain ⟨X, rfl⟩ := hbij.2 w
          rw [Matrix.mulVec_mulVec, hgc X.1 X.2, ← Matrix.mulVec_mulVec, ← hu,
              Matrix.mulVec_mulVec, hcomm X.1 X.2 u.1 u.2, ← Matrix.mulVec_mulVec]
        refine ⟨u, ?_, hgu⟩
        rw [hgu] at hgO
        have h1 := (isO_iff_adjMat_mul ha u.1).mp hgO
        rw [hcomm (adjMat a u.1) (hadj u.1 u.2) u.1 u.2] at h1
        exact h1
      · rintro ⟨u, hu, rfl⟩
        refine ⟨(isO_iff_adjMat_mul ha u.1).mpr ?_, fun X hX => hcomm u.1 u.2 X hX⟩
        rw [hcomm (adjMat a u.1) (hadj u.1 u.2) u.1 u.2]
        exact hu
  -- Part 4a: Existence (even n)
  · intro ⟨m, hm⟩
    have hn_eq : n = 2 * m := by omega
    subst hn_eq
    let d : Fin m → K := fun j => a ⟨2 * j.1 + 1, by omega⟩ / a ⟨2 * j.1, by omega⟩
    let w : Fin m → K := fun j => a ⟨2 * j.1, by omega⟩
    have hd : ∀ j, d j ≠ 0 := fun j => div_ne_zero (ha _) (ha _)
    have hw : ∀ j, w j ≠ 0 := fun j => ha _
    obtain ⟨cr, alg, hfin, σ, θ, lam, haddQ, hsmulQ, hσ, hθ, hlam, htr, htb⟩ :=
      quadProd_inst K h2 m d hd w hw
    letI : CommRing (QProd K m) := cr
    letI : Algebra K (QProd K m) := alg
    let e : QProd K m ≃ₗ[K] (Fin (2 * m) → K) := {
      toFun := fun f i =>
        if h : i.1 % 2 = 0 then (f.coords ⟨i.1 / 2, by omega⟩).1
        else (f.coords ⟨i.1 / 2, by omega⟩).2
      invFun := fun v => ⟨fun j => (v ⟨2 * j.1, by omega⟩, v ⟨2 * j.1 + 1, by omega⟩)⟩
      left_inv := fun f => by
        apply qprod_ext <;> intro j
        · dsimp; have : (2 * j.1) % 2 = 0 := by omega
          simp [this]
        · dsimp; have : (2 * j.1 + 1) % 2 ≠ 0 := by omega
          simp [this, show (2 * j.1 + 1) / 2 = j.1 by omega]
      right_inv := fun v => by
        funext i; by_cases h : i.1 % 2 = 0
        · simp [h]; congr 1; apply Fin.ext; dsimp; omega
        · simp [h]; congr 1; apply Fin.ext; dsimp; omega
      map_add' := fun f g => by
        funext i; by_cases h : i.1 % 2 = 0 <;> simp only [h, ↓reduceDIte, Pi.add_apply, haddQ]
      map_smul' := fun c f => by
        funext i; by_cases h : i.1 % 2 = 0 <;> simp only [h, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hsmulQ]
    }
    refine ⟨QProd K m, cr, alg, hfin, σ, θ, lam, e, hσ, hθ, hlam, htr, ?_⟩
    intro x y
    unfold traceBilin
    rw [htb]
    unfold diagBilin
    let pairEquiv : Fin m × Fin 2 ≃ Fin (2 * m) := {
      toFun := fun ⟨j, b⟩ => ⟨2 * j.1 + b.1, by omega⟩
      invFun := fun i => (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, by omega⟩)
      left_inv := fun ⟨j, b⟩ => by apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
      right_inv := fun i => by apply Fin.ext; dsimp; omega
    }
    rw [← pairEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_two]
    have h0 : (2 * j.1 + 0) % 2 = 0 := by omega
    have h0a : (2 * j.1) % 2 = 0 := by omega
    have h1 : (2 * j.1 + 1) % 2 ≠ 0 := by omega
    have hd0 : (2 * j.1 + 0) / 2 = j.1 := by omega
    have hd0a : (2 * j.1) / 2 = j.1 := by omega
    have hd1 : (2 * j.1 + 1) / 2 = j.1 := by omega
    simp only [pairEquiv, Equiv.coe_fn_mk, e, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, Fin.val_zero, Fin.val_one, add_zero, h0, h0a, h1, hd0, hd0a, hd1,
      ↓reduceDIte, Fin.eta, d, w]
    have haj := ha ⟨2 * j.1, by omega⟩
    field_simp [haj]
  -- Part 4b: Existence (odd n)
  · intro ⟨m, hm⟩
    have hn_eq : n = 2 * m + 1 := by omega
    subst hn_eq
    let d : Fin m → K := fun j => a ⟨2 * j.1 + 1, by omega⟩ / a ⟨2 * j.1, by omega⟩
    let w : Fin m → K := fun j => a ⟨2 * j.1, by omega⟩
    have hd : ∀ j, d j ≠ 0 := fun j => div_ne_zero (ha _) (ha _)
    have hw : ∀ j, w j ≠ 0 := fun j => ha _
    obtain ⟨cr, alg, hfin, σ, θ, lam, haddQ, hsmulQ, hσ, hθ, hlam, htr, htb⟩ :=
      quadProd_inst K h2 m d hd w hw
    letI : CommRing (QProd K m) := cr
    letI : Algebra K (QProd K m) := alg
    let c : K := a ⟨2 * m, by omega⟩
    have hc : c ≠ 0 := ha _
    let e : (QProd K m × K) ≃ₗ[K] (Fin (2 * m + 1) → K) := {
      toFun := fun ⟨f, r⟩ i =>
        if hlast : i.1 = 2 * m then r
        else if h : i.1 % 2 = 0 then (f.coords ⟨i.1 / 2, by omega⟩).1
        else (f.coords ⟨i.1 / 2, by omega⟩).2
      invFun := fun v => (⟨fun j => (v ⟨2 * j.1, by omega⟩, v ⟨2 * j.1 + 1, by omega⟩)⟩,
        v ⟨2 * m, by omega⟩)
      left_inv := fun ⟨f, r⟩ => by
        apply Prod.ext
        · apply qprod_ext <;> intro j
          · dsimp
            have h1 : 2 * j.1 ≠ 2 * m := by omega
            have h2' : (2 * j.1) % 2 = 0 := by omega
            simp [h1, h2']
          · dsimp
            have h1 : 2 * j.1 + 1 ≠ 2 * m := by omega
            simp [h1, show (2 * j.1 + 1) / 2 = j.1 by omega]
        · simp
      right_inv := fun v => by
        funext i
        by_cases hlast : i.1 = 2 * m
        · simp [hlast]; congr 1; exact Fin.ext hlast.symm
        · by_cases h : i.1 % 2 = 0
          · simp [hlast, h]; congr 1; apply Fin.ext; dsimp; omega
          · simp [hlast, h]; congr 1; apply Fin.ext; dsimp; omega
      map_add' := fun ⟨f₁, r₁⟩ ⟨f₂, r₂⟩ => by
        funext i; by_cases hl : i.1 = 2 * m
        · simp only [hl, ↓reduceDIte, Pi.add_apply, Prod.snd_add]
        · by_cases h : i.1 % 2 = 0 <;> simp only [hl, h, ↓reduceDIte, Pi.add_apply, Prod.fst_add, haddQ]
      map_smul' := fun k ⟨f, r⟩ => by
        funext i; by_cases hl : i.1 = 2 * m
        · simp only [hl, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_snd]
        · by_cases h : i.1 % 2 = 0 <;> simp only [hl, h, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_fst, hsmulQ]
    }
    refine ⟨QProd K m, cr, alg, hfin, σ, θ, lam, c, e, hσ, hθ, hlam, htr, hc, ?_⟩
    intro x y r s
    unfold traceBilin
    rw [htb]
    unfold diagBilin
    rw [Fin.sum_univ_castSucc]
    refine congrArg₂ (· + ·) ?_ ?_
    · let pairEquiv : Fin m × Fin 2 ≃ Fin (2 * m) := {
        toFun := fun ⟨j, b⟩ => ⟨2 * j.1 + b.1, by omega⟩
        invFun := fun i => (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, by omega⟩)
        left_inv := fun ⟨j, b⟩ => by apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
        right_inv := fun i => by apply Fin.ext; dsimp; omega
      }
      rw [← pairEquiv.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.sum_univ_two]
      have hl0 : 2 * j.1 + 0 ≠ 2 * m := by omega
      have hl0a : 2 * j.1 ≠ 2 * m := by omega
      have hl1 : 2 * j.1 + 1 ≠ 2 * m := by omega
      have h0 : (2 * j.1 + 0) % 2 = 0 := by omega
      have h0a : (2 * j.1) % 2 = 0 := by omega
      have h1 : (2 * j.1 + 1) % 2 ≠ 0 := by omega
      have hd0 : (2 * j.1 + 0) / 2 = j.1 := by omega
      have hd0a : (2 * j.1) / 2 = j.1 := by omega
      have hd1 : (2 * j.1 + 1) / 2 = j.1 := by omega
      simp only [pairEquiv, Equiv.coe_fn_mk, e, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, Fin.val_castSucc, Fin.castSucc_mk, Fin.val_zero, Fin.val_one, add_zero,
        hl0, hl0a, hl1, h0, h0a, h1, hd0, hd0a, hd1, ↓reduceDIte, Fin.eta, d, w]
      have haj := ha ⟨2 * j.1, by omega⟩
      field_simp [haj]
    · have hl : (Fin.last (2 * m)).1 = 2 * m := rfl
      simp only [e, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hl, ↓reduceDIte, c]
      rfl

end OMA.S_mo_489842

theorem OMA.solution : type_of% @OMA.S_mo_489842.main :=
  OMA.S_mo_489842.checkedAnswer
