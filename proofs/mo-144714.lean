import OMAStatements.S_mo_144714
/- Source: https://mathoverflow.net/questions/144714
Credit: @Kay0k1
Rank-two Weil-Deligne linear algebra with nonzero monodromy in Jordan coordinates: the scaling relation forces simultaneous upper triangularity and the diagonal ratio. No p-adic comparison or Langlands claim.
-/

theorem OMA.solution : type_of% @OMA.S_mo_144714.main :=
  fun _ _ _ _ _ =>
    ⟨fun h g => by simpa [and_comm] using h g 0 1, fun h _ _ _ => by simp [h _, mul_assoc]⟩
