import Erdos1052Z11MixedDenominatorFourFactorProduct
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11OrderedMixedDenominatorPrefix

open scoped BigOperators
open OMA.Erdos1052Z11MixedDenominatorGap (exists_mixed_denominator_prefix_of_scale_of_card)
open private W from Erdos1052Z11Without240283
open private prod_le_of_dense_prefixes from Erdos1052Z11MixedDenominatorFourFactorProduct

set_option maxRecDepth 14000

private theorem exists_least_subset_of_card_le {D : Finset ℕ} {k : ℕ} (hk : k ≤ D.card) :
    ∃ U ⊆ D, U.card = k ∧ ∀ p ∈ U, ∀ q ∈ D \ U, p < q := by
  induction k generalizing D with
  | zero => exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ k ih =>
    have hD : D.Nonempty := Finset.card_pos.mp (by omega)
    let a := D.min' hD
    have ha : a ∈ D := D.min'_mem hD
    have hErase : k ≤ (D.erase a).card := by
      rw [Finset.card_erase_of_mem ha]
      omega
    obtain ⟨V, hVD, hVCard, hVOrder⟩ := ih hErase
    have haV : a ∉ V := fun h => Finset.notMem_erase a D (hVD h)
    refine ⟨insert a V, Finset.insert_subset ha (hVD.trans (Finset.erase_subset _ _)), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem haV, hVCard]
    · intro p hp q hq
      obtain ⟨hqD, hqOut⟩ := Finset.mem_sdiff.mp hq
      have hqa : q ≠ a := fun h => hqOut (Finset.mem_insert.mpr (Or.inl h))
      rcases Finset.mem_insert.mp hp with rfl | hpV
      · exact (D.min'_le q hqD).lt_of_ne hqa.symm
      · exact hVOrder p hpV q (Finset.mem_sdiff.mpr
          ⟨Finset.mem_erase.mpr ⟨hqa, hqD⟩, fun hqV => hqOut (Finset.mem_insert_of_mem hqV)⟩)

/-- The least prefix and its subset product bounds with an arbitrary
cardinality bound for the tail. -/
theorem exists_ordered_mixed_denominator_prefix_with_subset_product_of_card {D : Finset ℕ}
    {R : ℚ} {d k L : ℕ}
    (hDCard : D.card ≤ d) (hK : k ≤ D.card) (hPos : ∀ p ∈ D, 0 < p)
    (hR : 0 ≤ R) (hScale : 2 * (2 ^ d - 1) * R.den < L) (hBalance : R * (∏ p ∈ D, W p) = 2) :
    ∃ U ⊆ D, U.card = k ∧ (∀ p ∈ U, p < L ^ (2 ^ (k - 1))) ∧
      (∀ p ∈ U, ∀ q ∈ D \ U, p < q) ∧
      ∀ H ⊆ U, (∏ p ∈ H, p) ≤ L ^ (2 ^ k - 2 ^ (k - H.card)) := by
  obtain ⟨U, hUD, hUCard, hOrder⟩ := exists_least_subset_of_card_le hK
  have hPrefixes (j : ℕ) (hj : j ≤ k) :
      ∃ V ⊆ U, V.card = j ∧ ∀ p ∈ V, p < L ^ (2 ^ (j - 1)) := by
    obtain ⟨V, hVD, hVCard, hVSmall, _⟩ :=
      exists_mixed_denominator_prefix_of_scale_of_card (k := j)
        hDCard (hj.trans hK) hPos hR hScale hBalance
    by_cases hVU : V ⊆ U
    · exact ⟨V, hVU, hVCard, hVSmall⟩
    · obtain ⟨q, hq⟩ := Finset.sdiff_nonempty.mpr hVU
      obtain ⟨hqV, hqU⟩ := Finset.mem_sdiff.mp hq
      obtain ⟨T, hTU, hTCard⟩ := Finset.exists_subset_card_eq (hUCard.symm ▸ hj)
      exact ⟨T, hTU, hTCard, fun p hp =>
        (hOrder p (hTU hp) q (Finset.mem_sdiff.mpr ⟨hVD hqV, hqU⟩)).trans (hVSmall q hqV)⟩
  obtain ⟨V, hVU, hVCard, hVSmall⟩ := hPrefixes k le_rfl
  have hEq : V = U := Finset.eq_of_subset_of_card_le hVU (by rw [hUCard, hVCard])
  refine ⟨U, hUD, hUCard, hEq ▸ hVSmall, hOrder, ?_⟩
  intro H hHU
  exact prod_le_of_dense_prefixes hUCard hHU hPrefixes

/-- The least prefix retains its strict order against the complement
and supplies the ranked product bound for each subcollection. -/
theorem exists_ordered_mixed_denominator_prefix_with_subset_product {D : Finset ℕ}
    {R : ℚ} {k L : ℕ}
    (hDCard : D.card ≤ 9) (hK : k ≤ D.card) (hPos : ∀ p ∈ D, 0 < p)
    (hR : 0 ≤ R) (hScale : 1022 * R.den < L) (hBalance : R * (∏ p ∈ D, W p) = 2) :
    ∃ U ⊆ D, U.card = k ∧ (∀ p ∈ U, p < L ^ (2 ^ (k - 1))) ∧
      (∀ p ∈ U, ∀ q ∈ D \ U, p < q) ∧
      ∀ H ⊆ U, (∏ p ∈ H, p) ≤ L ^ (2 ^ k - 2 ^ (k - H.card)) := by
  exact exists_ordered_mixed_denominator_prefix_with_subset_product_of_card (d := 9)
    hDCard hK hPos hR hScale hBalance

/-- The smallest denominators inherit all the prefix bounds, so every
subcollection uses at most the largest available rank exponents. -/
theorem exists_mixed_denominator_prefix_with_subset_product {D : Finset ℕ}
    {R : ℚ} {k L : ℕ}
    (hDCard : D.card ≤ 9) (hK : k ≤ D.card) (hPos : ∀ p ∈ D, 0 < p)
    (hR : 0 ≤ R) (hScale : 1022 * R.den < L) (hBalance : R * (∏ p ∈ D, W p) = 2) :
    ∃ U ⊆ D, U.card = k ∧ (∀ p ∈ U, p < L ^ (2 ^ (k - 1))) ∧
      ∀ H ⊆ U, (∏ p ∈ H, p) ≤ L ^ (2 ^ k - 2 ^ (k - H.card)) := by
  obtain ⟨U, hUD, hUCard, hUSmall, _, hProducts⟩ :=
    exists_ordered_mixed_denominator_prefix_with_subset_product hDCard hK hPos hR hScale hBalance
  exact ⟨U, hUD, hUCard, hUSmall, hProducts⟩

#print axioms exists_ordered_mixed_denominator_prefix_with_subset_product_of_card
#print axioms exists_ordered_mixed_denominator_prefix_with_subset_product
#print axioms exists_mixed_denominator_prefix_with_subset_product

end OMA.Erdos1052Z11OrderedMixedDenominatorPrefix
