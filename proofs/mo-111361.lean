import OMAStatements.S_mo_111361
/- Source: https://mathoverflow.net/questions/111361
Credit: @Kay0k1
Collapse mechanism for an externally countable family of dense requirements: a descending refinement sequence meeting them all. Abstract forcing lemma only, not independence or interpretability in second-order arithmetic.
-/

theorem OMA.solution : type_of% @OMA.S_mo_111361.main :=
  fun _ _ _ h p => by
    choose g a b using h
    exact ⟨Nat.rec p g, rfl, antitone_nat_of_succ_le fun _ => a _ _, fun _ => b _ _⟩
