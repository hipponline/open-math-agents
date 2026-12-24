import OMAReductions.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1_H2_R2

-- Step opg-non-edges-vs-feedback-edge-sets-in-digraphs.R1.H2.R2.H1:
-- a digraph with no opposite arcs and no directed triangle extends to a maximal one.

/-!
Add arcs one at a time. If two distinct vertices `x`, `y` are joined in neither direction and
no vertex `z` has arcs `y → z` and `z → x`, then the arc `x → y` can be added: it creates no
pair of opposite arcs, and a directed triangle through the new arc would need exactly such a
`z`. Each addition increases the number of arcs, which is at most the number of ordered pairs,
so the process stops, and it can only stop at a digraph where no such pair is left.
-/

namespace Saturate

variable {V : Type} [Fintype V]

/-- `H` contains `G`, has no pair of opposite arcs, and has no directed triangle. -/
def Good (G H : Digraph V) : Prop :=
  (∀ x y, G.Adj x y → H.Adj x y) ∧ (∀ x y, H.Adj x y → ¬ H.Adj y x) ∧
    ∀ x y z, H.Adj x y → H.Adj y z → ¬ H.Adj z x

/-- No arc can be added between two non-adjacent vertices without closing a directed triangle. -/
def Full (H : Digraph V) : Prop :=
  ∀ x y, x ≠ y → ¬ H.Adj x y → ¬ H.Adj y x → ∃ z, H.Adj y z ∧ H.Adj z x

/-- The number of arcs. -/
noncomputable def arcs (H : Digraph V) : ℕ := {p : V × V | H.Adj p.1 p.2}.ncard

lemma arcs_le (H : Digraph V) : arcs H ≤ Fintype.card (V × V) :=
  (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq
    (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])

/-- A digraph that is not yet full gains an arc. -/
lemma extend (G H : Digraph V) (hH : Good G H) (hs : ¬ Full H) :
    ∃ H' : Digraph V, Good G H' ∧ arcs H < arcs H' := by
  simp only [Full, not_forall, not_exists, not_and] at hs
  obtain ⟨x, y, hxy, h1, h2, h3⟩ := hs
  refine ⟨⟨fun a b => H.Adj a b ∨ (a = x ∧ b = y)⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact fun a b h => Or.inl (hH.1 a b h)
  · rintro a b (h | ⟨ha, hb⟩) (h' | ⟨hb', ha'⟩)
    · exact hH.2.1 a b h h'
    · rw [ha', hb'] at h
      exact h2 h
    · rw [hb, ha] at h'
      exact h2 h'
    · exact hxy (ha.symm.trans ha')
  · rintro a b c (hab | ⟨ha, hb⟩) (hbc | ⟨hb', hc⟩) (hca | ⟨hc', ha'⟩)
    · exact hH.2.2 a b c hab hbc hca
    · rw [hc'] at hbc
      rw [ha'] at hab
      exact h3 b hab hbc
    · rw [hb'] at hab
      rw [hc] at hca
      exact h3 a hca hab
    · exact hxy (hc'.symm.trans hc)
    · rw [hb] at hbc
      rw [ha] at hca
      exact h3 c hbc hca
    · exact hxy (ha.symm.trans ha')
    · exact hxy (hb'.symm.trans hb)
    · exact hxy (ha.symm.trans ha')
  · refine Set.ncard_lt_ncard ⟨fun p hp => Or.inl hp, fun hsub => ?_⟩
    have h : H.Adj x y ∨ (x = x ∧ y = y) := Or.inr ⟨rfl, rfl⟩
    exact h1 (hsub (a := (x, y)) h)

/-- Keep adding arcs. The number of arcs is bounded, so the process stops at a full digraph. -/
theorem saturate (G : Digraph V) (n : ℕ) : ∀ H : Digraph V, Good G H →
    Fintype.card (V × V) ≤ arcs H + n → ∃ K : Digraph V, Good G K ∧ Full K := by
  induction n with
  | zero =>
    intro H hH hn
    by_contra hK
    obtain ⟨H', -, hlt⟩ := extend G H hH fun h => hK ⟨H, hH, h⟩
    have := arcs_le H'
    omega
  | succ n ih =>
    intro H hH hn
    by_cases hs : Full H
    · exact ⟨H, hH, hs⟩
    · obtain ⟨H', hH', hlt⟩ := extend G H hH hs
      exact ih H' hH' (by omega)

end Saturate

theorem OMA.solution : OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1_H2_R2.H1 := by
  intro V _ G h1 h2
  obtain ⟨K, ⟨k1, k2, k3⟩, k4⟩ :=
    Saturate.saturate G (Fintype.card (V × V)) G ⟨fun _ _ h => h, h1, h2⟩ (by omega)
  exact ⟨K, k1, k2, k3, k4⟩
