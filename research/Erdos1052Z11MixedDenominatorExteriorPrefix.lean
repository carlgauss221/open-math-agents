import Erdos1052Z11OrderedMixedDenominatorPrefix
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11MixedDenominatorExteriorPrefix

open scoped BigOperators
open OMA.Erdos1052Z11OrderedMixedDenominatorPrefix
  (exists_ordered_mixed_denominator_prefix_with_subset_product)
open private W from Erdos1052Z11Without240283

/-- Once the large exceptional denominator is above the four-element
prefix, removing the other exception leaves at least three ordered
exterior denominators with the same subset product bounds. -/
theorem exists_mixed_denominator_exterior_prefix {G : Finset ℕ}
    {R : ℚ} {a q L : ℕ}
    (hCard : (insert a (insert q G)).card = 9)
    (hPos : ∀ p ∈ insert a (insert q G), 0 < p)
    (hR : 0 ≤ R) (hScale : 1022 * R.den < L)
    (hBalance : R * (∏ p ∈ insert a (insert q G), W p) = 2)
    (ha : L ^ 8 ≤ a) (hqNotG : q ∉ G) :
    ∃ U ⊆ G, 3 ≤ U.card ∧ (∀ p ∈ U, p < L ^ 8) ∧
      (∀ p ∈ U, ∀ z ∈ G \ U, p < z) ∧
      ∀ V ⊆ U, (∏ p ∈ V, p) ≤ L ^ (16 - 2 ^ (4 - V.card)) := by
  let D := insert a (insert q G)
  change D.card = 9 at hCard
  obtain ⟨T, hTD, hTCard, hTSmall, hTOrder, hProducts⟩ :=
    exists_ordered_mixed_denominator_prefix_with_subset_product (D := D) (k := 4)
      (by omega) (by omega) hPos hR hScale hBalance
  have haNotT : a ∉ T := fun h => (hTSmall a h).not_ge ha
  let U := T.erase q
  have hUT : U ⊆ T := Finset.erase_subset _ _
  have hUG : U ⊆ G := by
    intro p hp
    obtain ⟨hpq, hpT⟩ := Finset.mem_erase.mp hp
    have hpa : p ≠ a := fun he => haNotT (he ▸ hpT)
    have hpInsert := (Finset.mem_insert.mp (hTD hpT)).resolve_left hpa
    exact (Finset.mem_insert.mp hpInsert).resolve_left hpq
  have hUCard : 3 ≤ U.card := by
    change 3 ≤ (T.erase q).card
    by_cases hqT : q ∈ T
    · rw [Finset.card_erase_of_mem hqT, hTCard]
    · have hEq : T.erase q = T := by
        ext p
        simp only [Finset.mem_erase]
        exact ⟨And.right, fun hp => ⟨fun he => hqT (he ▸ hp), hp⟩⟩
      rw [hEq, hTCard]
      decide
  refine ⟨U, hUG, hUCard, fun p hp => hTSmall p (hUT hp), ?_, ?_⟩
  · intro p hp z hz
    obtain ⟨hzG, hzU⟩ := Finset.mem_sdiff.mp hz
    have hzq : z ≠ q := fun he => hqNotG (he ▸ hzG)
    have hzNotT : z ∉ T := fun hzT => hzU (Finset.mem_erase.mpr ⟨hzq, hzT⟩)
    have hzD : z ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzG)
    exact hTOrder p (hUT hp) z (Finset.mem_sdiff.mpr ⟨hzD, hzNotT⟩)
  · intro V hVU
    exact hProducts V (hVU.trans hUT)

#print axioms exists_mixed_denominator_exterior_prefix

end OMA.Erdos1052Z11MixedDenominatorExteriorPrefix
