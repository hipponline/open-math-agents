import OMAStatements.S_mo_137947

/-!
Source: https://mathoverflow.net/questions/137947
Credit: @Kay0k1

Split BRST extension case: adjoining a contractible pair to any additive complex preserves cohomology. Every extended cycle admits a base representative, and two base representatives differ by an extended boundary exactly when they differ by a base boundary. No OPE computation or general W-algebra splitting asserted.
-/

theorem OMA.solution : type_of% @OMA.S_mo_137947.main :=
  fun _ _ _ _ _ h =>
    ⟨by simp [h], fun ⟨x, b, _⟩ _ => ⟨x, by simp_all, (0, 0, b), by simp_all⟩, by aesop⟩
