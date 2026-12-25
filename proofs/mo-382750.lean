import OMAStatements.S_mo_382750

-- Credit: @hipponline

theorem OMA.solution : type_of% @OMA.S_mo_382750.main :=
  fun _ _ _ h e he =>
    ⟨e ∘ Set.inclusion h, he.comp (.inclusion h), by ext; simp; aesop⟩
