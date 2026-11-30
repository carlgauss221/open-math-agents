import Erdos1052Z11FiveLargeElevenExclusionData

namespace OMA.Erdos1052Z11FiveLargeElevenHalfIndexSieve

open OMA.Erdos1052Z11NearSixteenElevenHalfIndexSieve
  (nearSixteenElevenSurvivors nearUpperElevenExcluded)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve (elevenSurvivors)
open OMA.Erdos1052Z11FiveLargeElevenWitnesses (fiveLargeElevenExcludedByDivisor)
open OMA.Erdos1052Z11FiveLargeElevenWitnessDisjoint (five_large_eleven_exclusions_disjoint)
open OMA.Erdos1052Z11FiveLargeElevenWindowCounts
  (old_eleven_window_card_19445 old_eleven_window_card_16091)
open OMA.Erdos1052Z11FiveLargeElevenExclusionData
  (new_divisor_index_data excluded_eleven_window_card_19445 excluded_eleven_window_card_16091)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

/-- Remaining eleven half-indices at the uniform valuation cutoff. -/
def elevenSurvivors19445 : Finset ℕ :=
  (nearSixteenElevenSurvivors.filter fun t => t < 19445) \
    insert 521 fiveLargeElevenExcludedByDivisor

/-- Remaining eleven half-indices at the tighter cutoff for a close profile. -/
def nearElevenSurvivors16091 : Finset ℕ :=
  (nearSixteenElevenSurvivors.filter fun t => t < 16091) \
    insert 521 fiveLargeElevenExcludedByDivisor

private theorem excluded_indices_subset :
    insert 521 fiveLargeElevenExcludedByDivisor ⊆ nearSixteenElevenSurvivors := by
  intro t ht
  unfold nearSixteenElevenSurvivors
  apply Finset.mem_union.mpr
  rcases Finset.mem_insert.mp ht with rfl | ht
  · exact Or.inl (by decide +kernel : 521 ∈ elevenSurvivors)
  rcases new_divisor_index_data ht with h587 | hData
  · subst t
    exact Or.inl (by decide +kernel : 587 ∈ elevenSurvivors)
  obtain ⟨htLo, htHi, htPrime⟩ := hData
  have htUpper : t < 20538 := htHi.trans (by decide)
  have htOut : t ∉ nearUpperElevenExcluded :=
    fun htOld => Finset.disjoint_left.mp five_large_eleven_exclusions_disjoint ht htOld
  exact Or.inr (Finset.mem_sdiff.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨htLo, htUpper⟩, htPrime⟩, htOut⟩)

private theorem survivor_card {H k l : ℕ}
    (hOld : (nearSixteenElevenSurvivors.filter (fun t => t < H)).card = k)
    (hNew : ((insert 521 fiveLargeElevenExcludedByDivisor).filter (fun t => t < H)).card = l) :
    ((nearSixteenElevenSurvivors.filter (fun t => t < H)) \
      insert 521 fiveLargeElevenExcludedByDivisor).card = k - l := by
  let old := nearSixteenElevenSurvivors.filter (fun t => t < H)
  let excluded := insert 521 fiveLargeElevenExcludedByDivisor
  have hEq : old \ excluded = old \ excluded.filter (fun t => t < H) := by
    apply Finset.Subset.antisymm
    · exact Finset.sdiff_subset_sdiff_right old (Finset.filter_subset _ _)
    · intro t ht
      obtain ⟨hMem, hOut⟩ := Finset.mem_sdiff.mp ht
      have htLt : t < H := (Finset.mem_filter.mp hMem).2
      exact Finset.mem_sdiff.mpr
        ⟨hMem, fun he => hOut (Finset.mem_filter.mpr ⟨he, htLt⟩)⟩
  have hSub : excluded.filter (fun t => t < H) ⊆ old := by
    intro t ht
    obtain ⟨hMem, hLt⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨excluded_indices_subset hMem, hLt⟩
  change (old \ excluded).card = k - l
  calc
    _ = (old \ excluded.filter (fun t => t < H)).card := congrArg Finset.card hEq
    _ = old.card - (excluded.filter (fun t => t < H)).card := Finset.card_sdiff_of_subset hSub
    _ = _ := congrArg₂ Nat.sub hOld hNew

/-- The two refined catalogs contain 809 and 656 entries. -/
theorem eleven_survivor_counts :
    elevenSurvivors19445.card = 809 ∧ nearElevenSurvivors16091.card = 656 := by
  exact ⟨survivor_card old_eleven_window_card_19445 excluded_eleven_window_card_19445,
    survivor_card old_eleven_window_card_16091 excluded_eleven_window_card_16091⟩

#print axioms eleven_survivor_counts

end OMA.Erdos1052Z11FiveLargeElevenHalfIndexSieve
