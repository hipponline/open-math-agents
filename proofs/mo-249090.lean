import OMAStatements.S_mo_249090

theorem OMA.solution : type_of% @OMA.S_mo_249090.main := by
  intro _ _ _ _ _ hf hg h1 h2
  simpa [Set.EqOn] using
    isPreconnected_univ.eq_or_eq_neg_of_sq_eq hf.continuousOn hg.continuousOn (fun _ _ => h2 _)
      (by simp [h1])
