import OMAStatements.S_mo_509401
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_509401.main := by
  intro s k hsk f
  have hf : ∀ z : ℂ, iteratedDeriv k f z =
      (∏ i ∈ Finset.range k, (((-(s : ℤ) : ℤ) : ℂ) - i)) * (z + 1) ^ (-(s : ℤ) - k) := by
    intro z
    have h1 := congrFun (iteratedDeriv_comp_add_const (n := k) (f := fun y : ℂ => y ^ (-(s : ℤ)))
      (s := (1 : ℂ))) z
    rw [show f = fun y : ℂ => (y + 1) ^ (-(s : ℤ)) from rfl, h1, iteratedDeriv_eq_iterate,
      iter_deriv_zpow]
  simp_rw [hf]
  rw [tsum_mul_left]
  have hprod : (∏ i ∈ Finset.range k, (((-(s : ℤ) : ℤ) : ℂ) - i)) =
      ∏ i ∈ Finset.range k, (-(s : ℂ) - i) := by
    apply Finset.prod_congr rfl; intro i _; push_cast; ring
  rw [hprod]
  congr 1
  have hre : 1 < (((s + k : ℕ) : ℂ)).re := by
    simp only [Complex.natCast_re]; exact_mod_cast hsk
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre]
  apply tsum_congr
  intro n
  rw [Complex.cpow_natCast, show (-(s : ℤ) - k) = -((s + k : ℕ) : ℤ) by push_cast; ring,
    zpow_neg, zpow_natCast, one_div]
