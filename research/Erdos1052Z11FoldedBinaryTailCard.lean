import Mathlib.Data.Finset.Card

namespace OMA.Erdos1052Z11FoldedBinaryTailCard

/-- Folding `Q` into the prefix leaves precisely the large elements outside `Q`. -/
theorem folded_binary_prefix_tail_eq {P C Q : Finset ℕ} {L : ℕ} :
    let T := P \ C
    let S := T.filter (fun p => p ≤ L)
    let G := T.filter (fun p => L < p)
    let D := (C ∪ (S \ Q)) ∪ Q
    P \ D = G \ Q.filter (fun p => L < p) := by
  dsimp only
  ext p
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hP, hD⟩
    have hC : p ∉ C := fun hc => hD (Or.inl (Or.inl hc))
    have hQ : p ∉ Q := fun hq => hD (Or.inr hq)
    have hL : L < p := Nat.lt_of_not_ge fun hp =>
      hD (Or.inl (Or.inr ⟨⟨⟨hP, hC⟩, hp⟩, hQ⟩))
    exact ⟨⟨⟨hP, hC⟩, hL⟩, fun hq => hQ hq.1⟩
  · rintro ⟨⟨⟨hP, hC⟩, hL⟩, hQ⟩
    refine ⟨hP, ?_⟩
    rintro ((hc | hs) | hq)
    · exact hC hc
    · exact (Nat.not_le_of_lt hL) hs.1.2
    · exact hQ ⟨hq, hL⟩

/-- The large elements in the folded support and those in the remaining
tail partition the original large set. -/
theorem folded_binary_prefix_tail_card {P C Q : Finset ℕ} {L : ℕ}
    (hQT : Q ⊆ P \ C) :
    let T := P \ C
    let S := T.filter (fun p => p ≤ L)
    let G := T.filter (fun p => L < p)
    let D := (C ∪ (S \ Q)) ∪ Q
    (P \ D).card + (Q.filter (fun p => L < p)).card = G.card := by
  dsimp only
  rw [folded_binary_prefix_tail_eq]
  apply Finset.card_sdiff_add_card_eq_card
  intro p hp
  obtain ⟨hpQ, hpL⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hQT hpQ, hpL⟩

end OMA.Erdos1052Z11FoldedBinaryTailCard
