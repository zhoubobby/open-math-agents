import OMAStatements.S_mo_287746
import Mathlib

open OMA.S_mo_287746

theorem OMA.solution : type_of% @OMA.S_mo_287746.main := by
  refine ⟨fun S _ a => ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rintro ⟨b, hab, x, y, hx, hy⟩
    have e1 : y * b = b * x := by
      calc y * b = y * ((b * b) * x) := by rw [← hx]
        _ = (y * (b * b)) * x := by simp only [mul_assoc]
        _ = b * x := by rw [← hy]
    have hee : b * x * (b * x) = b * x := by
      calc b * x * (b * x) = (y * b) * (b * x) := by rw [e1]
        _ = y * ((b * b) * x) := by simp only [mul_assoc]
        _ = y * b := by rw [← hx]
        _ = b * x := e1
    have heb : b * x * b = b := by
      calc b * x * b = y * b * b := by rw [e1]
        _ = y * (b * b) := by rw [mul_assoc]
        _ = b := hy.symm
    have hbe : b * (b * x) = b := by
      calc b * (b * x) = b * b * x := by rw [mul_assoc]
        _ = b := hx.symm
    refine ⟨b, hab, b * x, b * x * x * (b * x), hee, heb, hbe, ?_, ?_, ?_, ?_⟩
    · calc b * x * (b * x * x * (b * x)) = (b * x * (b * x)) * x * (b * x) := by
            simp only [mul_assoc]
        _ = b * x * x * (b * x) := by rw [hee]
    · calc b * x * x * (b * x) * (b * x) = b * x * x * ((b * x) * (b * x)) := by
            simp only [mul_assoc]
        _ = b * x * x * (b * x) := by rw [hee]
    · calc b * (b * x * x * (b * x)) = (b * (b * x)) * x * (b * x) := by simp only [mul_assoc]
        _ = b * x * (b * x) := by rw [hbe]
        _ = b * x := hee
    · calc b * x * x * (b * x) * b = b * x * x * (b * x * b) := by simp only [mul_assoc]
        _ = b * x * x * b := by rw [heb]
        _ = y * b * x * b := by rw [e1]
        _ = y * (b * x * b) := by simp only [mul_assoc]
        _ = y * b := by rw [heb]
        _ = b * x := e1
  · rintro ⟨b, hab, e, c, he, heb, hbe, hec, hce, hbc, hcb⟩
    refine ⟨b, hab, c, c, ?_, ?_⟩
    · calc b = b * e := hbe.symm
        _ = b * (b * c) := by rw [hbc]
        _ = b * b * c := by rw [mul_assoc]
    · calc b = e * b := heb.symm
        _ = c * b * b := by rw [hcb]
        _ = c * (b * b) := by rw [mul_assoc]
  · rintro ⟨b, hab, hb⟩
    refine ⟨b, hab, b, b, ?_, ?_⟩
    · rw [hb, hb]
    · rw [hb, hb]
  · refine ⟨Multiplicative (ZMod 2), inferInstance, Multiplicative.ofAdd 1, ?_, ?_⟩
    · unfold MutualInverses StronglyRegular; decide
    · unfold MutualInverses; decide
