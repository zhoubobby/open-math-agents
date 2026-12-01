import OMAStatements.S_oeis_a227369

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a227369.main) := by
  (intro h; have hk := h 3; revert hk; decide +kernel)
