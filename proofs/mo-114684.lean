import OMAStatements.S_mo_114684
/- Source: https://mathoverflow.net/questions/114684
Credit: @Kay0k1
Abstract joint image criterion with arbitrary character twists. Given the determinant law and surjectivity on parameters, maximality is equivalent to containing the full joint kernel. No modular independence theorem.
-/
-- Credit: @hipponline

theorem OMA.solution : type_of% @OMA.S_mo_114684.main :=
  fun _ _ _ _ _ _ _ _ r _ χ _ s l =>
    ⟨fun f h e => (f h).2 ⟨1, by simp [e]⟩,
     fun k h => ⟨fun ⟨g, e⟩ => ⟨χ g, e ▸ (l g).symm⟩,
      fun ⟨t, e⟩ =>
        let ⟨g, hg⟩ := s t
        let ⟨x, hx⟩ := k (h / r g) (by simp [l, hg, e])
        ⟨x * g, by simp [hx]⟩⟩⟩
