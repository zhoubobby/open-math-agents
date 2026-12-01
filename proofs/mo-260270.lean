import OMAStatements.S_mo_260270
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_260270.main := by
  intro G _ _ g
  constructor
  · rintro ⟨P, hPne, hP2, hg⟩
    have hPnt : Nontrivial P := (Subgroup.nontrivial_iff_ne_bot P).mpr hPne
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hZnt := hP2.center_nontrivial
    have hZ2 : IsPGroup 2 (Subgroup.center P) := hP2.to_subgroup _
    obtain ⟨n, hn, hcard⟩ := hZ2.nontrivial_iff_card.mp hZnt
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center P) 2
      (by rw [hcard]; exact dvd_pow_self 2 (Nat.pos_iff_ne_zero.mp hn))
    let E : Subgroup G :=
      { carrier := {x | x ∈ P ∧ (∀ y ∈ P, x * y = y * x) ∧ x ^ 2 = 1}
        one_mem' := ⟨P.one_mem, by simp, by simp⟩
        mul_mem' := by
          rintro a b ⟨haP, hac, ha2⟩ ⟨hbP, hbc, hb2⟩
          refine ⟨P.mul_mem haP hbP, fun y hy => ?_, ?_⟩
          · rw [mul_assoc, hbc y hy, ← mul_assoc, hac y hy, mul_assoc]
          · have hba := hbc a haP
            calc (a * b) ^ 2 = a * (b * a) * b := by simp only [sq, mul_assoc]
              _ = a * (a * b) * b := by rw [hba]
              _ = a ^ 2 * b ^ 2 := by simp only [sq, mul_assoc]
              _ = 1 := by rw [ha2, hb2, one_mul]
        inv_mem' := by
          rintro a ⟨haP, hac, ha2⟩
          refine ⟨P.inv_mem haP, fun y hy => ?_, by rw [inv_pow, ha2, inv_one]⟩
          calc a⁻¹ * y = a⁻¹ * (y * a) * a⁻¹ := by group
            _ = a⁻¹ * (a * y) * a⁻¹ := by rw [hac y hy]
            _ = y * a⁻¹ := by group }
    have hzE : (((z : P) : G)) ∈ E := by
      refine ⟨(z : P).prop, fun y hy => ?_, ?_⟩
      · have := Subgroup.mem_center_iff.mp z.prop ⟨y, hy⟩
        have := congrArg Subtype.val this
        simpa using this.symm
      · have h2 : z ^ 2 = 1 := by rw [← hz]; exact pow_orderOf_eq_one z
        have := congrArg (fun w : Subgroup.center P => ((w : P) : G)) h2
        simpa using this
    refine ⟨E, ?_, fun x hx => hx.2.2, ?_⟩
    · intro hbot
      have h := hzE
      rw [hbot, Subgroup.mem_bot] at h
      have : z = 1 := by
        apply Subtype.ext; apply Subtype.ext; simpa using h
      rw [this, orderOf_one] at hz
      omega
    · intro m
      constructor
      · rintro ⟨hmP, hcomm, hsq⟩
        refine ⟨(hg m).mp hmP, fun y hy => ?_, ?_⟩
        · have hy' : g⁻¹ * y * g ∈ P := by
            apply (hg (g⁻¹ * y * g)).mpr
            show g * (g⁻¹ * y * g) * g⁻¹ ∈ P
            simpa [mul_assoc] using hy
          have := hcomm _ hy'
          calc g * m * g⁻¹ * y = g * (m * (g⁻¹ * y * g)) * g⁻¹ := by group
            _ = g * ((g⁻¹ * y * g) * m) * g⁻¹ := by rw [this]
            _ = y * (g * m * g⁻¹) := by group
        · calc (g * m * g⁻¹) ^ 2 = g * m ^ 2 * g⁻¹ := by rw [sq, sq]; group
            _ = 1 := by rw [hsq]; group
      · rintro ⟨hmP, hcomm, hsq⟩
        refine ⟨(hg m).mpr hmP, fun y hy => ?_, ?_⟩
        · have hy' : g * y * g⁻¹ ∈ P := (hg y).mp hy
          have := hcomm _ hy'
          calc m * y = g⁻¹ * (g * m * g⁻¹ * (g * y * g⁻¹)) * g := by group
            _ = g⁻¹ * (g * y * g⁻¹ * (g * m * g⁻¹)) * g := by rw [this]
            _ = y * m := by group
        · calc m ^ 2 = g⁻¹ * (g * m * g⁻¹) ^ 2 * g := by rw [sq, sq]; group
            _ = 1 := by rw [hsq]; group
  · rintro ⟨E, hE, hexp, hg⟩
    refine ⟨E, hE, fun x => ⟨1, ?_⟩, hg⟩
    apply Subtype.ext
    simpa using hexp x x.prop
