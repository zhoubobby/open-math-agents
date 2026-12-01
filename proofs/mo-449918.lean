import OMAStatements.S_mo_449918
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_449918.main := by
  unfold OMA.S_mo_449918.RelaxedDelaunay OMA.S_mo_449918.InSteiner
  constructor <;>
  · intro t ht t' ht' P hP
    rintro ⟨s, u, hPeq, hin⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht ht'
    rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl <;>
      rcases hP with rfl | rfl | rfl <;>
      simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at hPeq <;>
      obtain ⟨h1, h2⟩ := hPeq <;>
      norm_num at h1 h2 <;>
      nlinarith [sq_nonneg (s - u), sq_nonneg (s + u), sq_nonneg s, sq_nonneg u]
