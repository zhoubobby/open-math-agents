import OMAStatements.S_mo_199057
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_199057.main := by
  intro A _ _ _ hB hff
  set B := AdicCompletion (IsLocalRing.maximalIdeal A) A
  have hinj : Function.Injective (Ideal.map (algebraMap A B)) :=
    Ideal.map_injective_of_faithfullyFlat
  have hsm : StrictMono (Ideal.map (algebraMap A B) : Ideal A → Ideal B) :=
    Monotone.strictMono_of_injective (fun I J h => Ideal.map_mono h) hinj
  have hwB : WellFoundedGT (Ideal B) := isNoetherian_iff'.mp hB
  exact isNoetherian_iff'.mpr hsm.wellFoundedGT
