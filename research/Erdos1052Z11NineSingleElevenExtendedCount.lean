import Erdos1052Z11NineSingleElevenExtendedAtTwenty
import Erdos1052Z11NineSingleElevenExtraPrimeCountLow
import Erdos1052Z11NineSingleElevenExtraPrimeCountHigh
import Erdos1052Z11NineSingleElevenExtraOverlapCount
import Erdos1052Z11FarSingleElevenCandidateCount
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSingleElevenExtendedCount

open OMA.Erdos1052Z11NineSingleElevenExtraPeriodicRows (elevenExtraIndexPass)
open OMA.Erdos1052Z11NineSingleElevenExtraPrimeRange
  (extraElevenIndexRange extra_eleven_index_range_length_join
    extra_eleven_low_length extra_eleven_middle_length extra_eleven_high_length)
open OMA.Erdos1052Z11NineSingleElevenExtraOverlapCount
  (extra_eleven_overlap_length extra_eleven_high_overlap_length)
open OMA.Erdos1052Z11NineSingleElevenExtendedAtTwenty
  (extendedSingleElevenCandidates farExtendedSingleElevenCandidates)
open OMA.Erdos1052Z11NearSingleElevenRefinedAtTwenty (nearSingleElevenRefinedCandidates)
open OMA.Erdos1052Z11NearSingleElevenOriginalFacts (near_prime_eleven_half_candidates_nodup)
open OMA.Erdos1052Z11NearSingleElevenDirectOverlap (single_eleven_direct_overlap_nodup)
open OMA.Erdos1052Z11NearPrimeElevenPeriodicIndexCheck (nearPrimeElevenIndexPass)
open OMA.Erdos1052Z11NearNineSingleElevenFactorAtTwenty (nearPrimeElevenHalfCandidates)
open OMA.Erdos1052Z11FarSingleElevenHighCounts (highOriginal highOverlap highOverlapTest)
open private candidates_eq_range from Erdos1052Z11NearSingleElevenOriginalFacts
open private overlap_is_in_original finset_difference_card_of_list_lengths
  from Erdos1052Z11NearSingleElevenRefinedAtTwenty
open private refined_high_eq high_overlap_subset from Erdos1052Z11FarSingleElevenCandidateCount
open private nearElevenSmallDivisorRowsRightLeftLeft from Erdos1052Z11NearElevenSmallDivisorData

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

private theorem filter_list_sdiff (left right : List ℕ) (pass : ℕ → Bool) :
    (left.toFinset \ right.toFinset).filter (fun t => pass t = true) =
      (left.filter pass).toFinset \ (right.filter pass).toFinset := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_sdiff, List.mem_toFinset, List.mem_filter]
  tauto

private theorem card_filtered_difference {left right : List ℕ} {a b : ℕ}
    (hSub : right.toFinset ⊆ left.toFinset) (hLeft : left.Nodup) (hRight : right.Nodup)
    (ha : (left.filter elevenExtraIndexPass).length = a)
    (hb : (right.filter elevenExtraIndexPass).length = b) :
    ((left.toFinset \ right.toFinset).filter (fun t => elevenExtraIndexPass t = true)).card = a - b := by
  have hFiltered : (right.filter elevenExtraIndexPass).toFinset ⊆
      (left.filter elevenExtraIndexPass).toFinset := by
    intro t ht
    obtain ⟨htRight,htCheck⟩ := List.mem_filter.mp (List.mem_toFinset.mp ht)
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_toFinset.mp (hSub (List.mem_toFinset.mpr htRight)), htCheck⟩)
  rw [filter_list_sdiff]
  exact finset_difference_card_of_list_lengths hFiltered
    (hLeft.filter _) (hRight.filter _) ha hb

private theorem common_periodic_length :
    (nearPrimeElevenHalfCandidates.filter elevenExtraIndexPass).length = 3680 := by
  have hLowMiddle : (extraElevenIndexRange 191 121047).length = 3580 :=
    extra_eleven_index_range_length_join
      (start := 191) (left := 60500) (right := 60547) (middle := 60691)
      rfl rfl extra_eleven_low_length extra_eleven_middle_length
  have hFull : (extraElevenIndexRange 191 124743).length = 3680 :=
    extra_eleven_index_range_length_join
      (start := 191) (left := 121047) (right := 3696) (middle := 121238)
      rfl rfl hLowMiddle extra_eleven_high_length
  exact (congrArg (fun xs : List ℕ => (xs.filter elevenExtraIndexPass).length)
    candidates_eq_range).trans hFull

theorem extended_single_eleven_candidates_card : extendedSingleElevenCandidates.card = 2103 :=
  card_filtered_difference overlap_is_in_original near_prime_eleven_half_candidates_nodup
    single_eleven_direct_overlap_nodup common_periodic_length extra_eleven_overlap_length

private theorem filters_commute (S : Finset ℕ) (pass : ℕ → Bool) :
    (S.filter (fun t => pass t = true)).filter (fun t => 121237 < t) =
      (S.filter (fun t => 121237 < t)).filter (fun t => pass t = true) := by
  ext t
  simp only [Finset.mem_filter]
  tauto

private theorem high_extended_eq :
    extendedSingleElevenCandidates.filter (fun t => 121237 < t) =
      (highOriginal.toFinset \ highOverlap.toFinset).filter (fun t => elevenExtraIndexPass t = true) :=
  (filters_commute nearSingleElevenRefinedCandidates elevenExtraIndexPass).trans
    (congrArg (fun s : Finset ℕ => s.filter (fun t => elevenExtraIndexPass t = true)) refined_high_eq)

private theorem high_extended_card :
    (extendedSingleElevenCandidates.filter (fun t => 121237 < t)).card = 70 := by
  have hOriginalNodup : highOriginal.Nodup :=
    (List.nodup_range' (s := 121238) (n := 3696)).filter nearPrimeElevenIndexPass
  have hOverlapNodup : highOverlap.Nodup :=
    List.pairwise_map.mpr ((nearElevenSmallDivisorRowsRightLeftLeft.ordered.filter highOverlapTest).imp ne_of_lt)
  exact (congrArg Finset.card high_extended_eq).trans
    (card_filtered_difference high_overlap_subset hOriginalNodup hOverlapNodup
      extra_eleven_high_length extra_eleven_high_overlap_length)

private theorem card_below_cut {S : Finset ℕ} {total above : ℕ} (hAll : S.card = total)
    (hAbove : (S.filter (fun t => 121237 < t)).card = above) :
    (S.filter (fun t => t ≤ 121237)).card = total - above := by
  have hPart := Finset.card_filter_add_card_filter_not (s := S) (fun t => t ≤ 121237)
  simp only [Nat.not_le, hAll, hAbove] at hPart
  omega

theorem far_extended_single_eleven_candidates_card : farExtendedSingleElevenCandidates.card = 2033 :=
  card_below_cut extended_single_eleven_candidates_card high_extended_card

#print axioms extended_single_eleven_candidates_card
#print axioms far_extended_single_eleven_candidates_card

end OMA.Erdos1052Z11NineSingleElevenExtendedCount
