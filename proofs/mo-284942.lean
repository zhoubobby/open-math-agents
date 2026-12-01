import OMAStatements.S_mo_284942
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_284942.main := by
  intro A _ hJ
  haveI : Ring.KrullDimLE 0 A := by
    apply Ring.KrullDimLE.mk₀
    intro q hq
    obtain ⟨p, hp, hqp⟩ := q.exists_le_maximal hq.ne_top
    have hqp' : q = p := by
      haveI := hp.isPrime
      have hJp : IsJacobsonRing (Localization.AtPrime p) := hJ p
      have hd : Disjoint (p.primeCompl : Set A) q := by
        rw [Set.disjoint_left]; intro x hx hxq; exact hx (hqp hxq)
      have hQ : (q.map (algebraMap A (Localization.AtPrime p))).IsPrime :=
        IsLocalization.isPrime_of_isPrime_disjoint p.primeCompl _ q hq hd
      have hjac := IsJacobsonRing.out hJp hQ.isRadical
      rw [IsLocalRing.jacobson_eq_maximalIdeal _ hQ.ne_top] at hjac
      have h1 := IsLocalization.under_map_of_isPrime_disjoint p.primeCompl
        (Localization.AtPrime p) hq hd
      rw [← hjac, Localization.AtPrime.under_maximalIdeal] at h1
      exact h1.symm
    rw [hqp']; exact hp
  infer_instance
