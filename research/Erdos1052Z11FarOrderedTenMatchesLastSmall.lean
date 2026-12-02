import Mathlib.Data.Finset.Card

namespace OMA.Erdos1052Z11FarOrderedTenMatchesLastSmall

/-- The first ten elements are the complement of the greatest element. -/
theorem ordered_ten_matches_last_small {S U V : Finset ℕ} {x p : ℕ}
    (hUS : U ⊆ S) (hUCard : U.card = 9) (hxS : x ∈ S \ U)
    (hOrder : ∀ q ∈ U, ∀ r ∈ S \ U, q < r) (hxMin : ∀ q ∈ S \ U, x ≤ q)
    (hVS : V ⊆ S) (hVCard : V.card = 10) (hOnly : S \ V = {p})
    (hLast : ∀ q ∈ V, q < p) : insert x U = V := by
  obtain ⟨hxIn, hxOut⟩ := Finset.mem_sdiff.mp hxS
  have hPrefixSub : insert x U ⊆ S := Finset.insert_subset_iff.mpr ⟨hxIn, hUS⟩
  have hPrefixCard : (insert x U).card = 10 := by
    rw [Finset.card_insert_of_notMem hxOut, hUCard]
  have hSCard : S.card = 11 := by
    have hCard := Finset.card_sdiff_add_card_eq_card hVS
    rw [hOnly, Finset.card_singleton, hVCard] at hCard
    exact hCard.symm
  have hLeftCard : (S \ insert x U).card = 1 := by
    rw [Finset.card_sdiff_of_subset hPrefixSub, hSCard, hPrefixCard]
  have hpOut : p ∉ insert x U := by
    intro hpIn
    obtain ⟨d, hd⟩ := Finset.card_pos.mp (show 0 < (S \ insert x U).card by
      rw [hLeftCard]
      decide)
    obtain ⟨hdS, hdOut⟩ := Finset.mem_sdiff.mp hd
    have hdV : d ∈ V := by
      by_contra hdNotV
      have hdLeft : d ∈ S \ V := Finset.mem_sdiff.mpr ⟨hdS, hdNotV⟩
      have hdEq : d = p := by simpa only [hOnly, Finset.mem_singleton] using hdLeft
      exact hdOut (by simpa only [hdEq] using hpIn)
    have hdOutsideU : d ∈ S \ U :=
      Finset.mem_sdiff.mpr ⟨hdS, fun hdU => hdOut (Finset.mem_insert_of_mem hdU)⟩
    rcases Finset.mem_insert.mp hpIn with rfl | hpU
    · exact (hLast d hdV).not_ge (hxMin d hdOutsideU)
    · exact (hLast d hdV).not_ge (hOrder p hpU d hdOutsideU).le
  apply Finset.eq_of_subset_of_card_le
  · intro q hq
    by_contra hqNotV
    have hqLeft : q ∈ S \ V := Finset.mem_sdiff.mpr ⟨hPrefixSub hq, hqNotV⟩
    have hqEq : q = p := by simpa only [hOnly, Finset.mem_singleton] using hqLeft
    exact hpOut (by simpa only [hqEq] using hq)
  · rw [hVCard, hPrefixCard]

#print axioms ordered_ten_matches_last_small

end OMA.Erdos1052Z11FarOrderedTenMatchesLastSmall
