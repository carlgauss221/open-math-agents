import Erdos1052Z11NineSingleElevenFermatCoverage
import Erdos1052Z11NineSingleElevenRemainingHalfIndexCoveragePart00
import Erdos1052Z11NineSingleElevenRemainingHalfIndexCoveragePart01
import Erdos1052Z11NineSingleElevenRemainingHalfIndexCoveragePart02
import Erdos1052Z11NineSingleElevenRemainingHalfIndexCoveragePart03
import Erdos1052Z11NineSingleElevenRemainingHalfIndexCoveragePart04
import Erdos1052Z11NineSingleElevenRemainingHalfIndexCoveragePart05
import Erdos1052Z11NineSingleElevenRemainingHalfIndexCoveragePart06
import Erdos1052Z11NineSingleElevenRemainingHalfIndexCoveragePart07
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSingleElevenRemainingHalfIndexCoverage

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11SingleElevenFinalCandidates (singleElevenFinalCandidates)
open OMA.Erdos1052Z11NineSingleElevenRemainingHalfIndices (remainingSingleElevenHalfIndices)
open OMA.Erdos1052Z11NearSingleElevenOriginalFacts (mem_near_prime_eleven_half_candidates)
open OMA.Erdos1052Z11NearSingleElevenDirectOverlap (singleElevenIndexAllowed singleElevenDirectOverlap)
open OMA.Erdos1052Z11NearNineElevenSmallDivisorExclusions (excludedNearElevenHalfIndices)
open OMA.Erdos1052Z11NearElevenSmallDivisorBlocks (DivisorBlock)
open OMA.Erdos1052Z11NearElevenSmallDivisorData
  (divisorRowsPart00 divisorRowsPart01 divisorRowsPart02 divisorRowsPart03 divisorRowsPart04 divisorRowsPart05)
open OMA.Erdos1052Z11SingleElevenObstructionData
  (singleElevenObstructions singleElevenObstructionsPart00 singleElevenObstructionsPart01
    singleElevenObstructionsPart02 singleElevenObstructionsPart05)
open private nearElevenSmallDivisorRowsLeft nearElevenSmallDivisorRowsRight
  nearElevenSmallDivisorRowsLeftLeft nearElevenSmallDivisorRowsLeftRight
  nearElevenSmallDivisorRowsLeftLeftLeft nearElevenSmallDivisorRowsLeftLeftRight
  nearElevenSmallDivisorRowsLeftRightLeft nearElevenSmallDivisorRowsLeftRightRight
  from Erdos1052Z11NearElevenSmallDivisorData
open private farObstructions block_191_47533 block_47533_121238 block_71807_121238
  from Erdos1052Z11SingleElevenObstructionData
open private mem_append_indices_left from Erdos1052Z11NineSingleElevenFermatCoverage

set_option Elab.async false
set_option maxRecDepth 18000

private theorem append_indices {lo mid hi m n : ℕ} {check : ℕ × ℕ → Bool}
    (left : DivisorBlock lo mid m check) (right : DivisorBlock mid hi n check)
    (hLeft : lo ≤ mid) (hRight : mid ≤ hi) :
    (left.append right hLeft hRight).indices = left.indices ++ right.indices := by
  change (left.rows ++ right.rows).map Prod.fst = left.rows.map Prod.fst ++ right.rows.map Prod.fst
  rw [List.map_append]

private theorem remaining_direct_tree_subset {t : ℕ} (ht : t ∈ remainingDirectTree.toList) :
    t ∈ excludedNearElevenHalfIndices := by
  have h01 : nearElevenSmallDivisorRowsLeftLeftLeft.indices =
      divisorRowsPart00.indices ++ divisorRowsPart01.indices :=
    append_indices divisorRowsPart00 divisorRowsPart01 (by decide) (by decide)
  have h23 : nearElevenSmallDivisorRowsLeftLeftRight.indices =
      divisorRowsPart02.indices ++ divisorRowsPart03.indices :=
    append_indices divisorRowsPart02 divisorRowsPart03 (by decide) (by decide)
  have h0123 : nearElevenSmallDivisorRowsLeftLeft.indices =
      nearElevenSmallDivisorRowsLeftLeftLeft.indices ++ nearElevenSmallDivisorRowsLeftLeftRight.indices :=
    append_indices nearElevenSmallDivisorRowsLeftLeftLeft nearElevenSmallDivisorRowsLeftLeftRight
      (by decide) (by decide)
  have h45 : nearElevenSmallDivisorRowsLeftRightLeft.indices =
      divisorRowsPart04.indices ++ divisorRowsPart05.indices :=
    append_indices divisorRowsPart04 divisorRowsPart05 (by decide) (by decide)
  rw [remainingDirectTree_matches, ← h01, ← h23, ← h0123, ← h45] at ht
  have hLeft : t ∈ nearElevenSmallDivisorRowsLeft.indices := by
    have hAppend : nearElevenSmallDivisorRowsLeft.indices =
        nearElevenSmallDivisorRowsLeftLeft.indices ++ nearElevenSmallDivisorRowsLeftRight.indices :=
      append_indices nearElevenSmallDivisorRowsLeftLeft nearElevenSmallDivisorRowsLeftRight
        (by decide) (by decide)
    rw [hAppend]
    rcases List.mem_append.mp ht with hLeftLeft | hLeftRight
    · exact List.mem_append_left _ hLeftLeft
    · exact List.mem_append_right _
        (mem_append_indices_left nearElevenSmallDivisorRowsLeftRightLeft nearElevenSmallDivisorRowsLeftRightRight
          (by decide) (by decide) hLeftRight)
  exact mem_append_indices_left nearElevenSmallDivisorRowsLeft nearElevenSmallDivisorRowsRight
    (by decide) (by decide) hLeft

private theorem remaining_obstruction_tree_subset {t : ℕ} (ht : t ∈ remainingObstructionTree.toList) :
    t ∈ singleElevenObstructions.indices := by
  have h01 : block_191_47533.indices =
      singleElevenObstructionsPart00.indices ++ singleElevenObstructionsPart01.indices :=
    append_indices singleElevenObstructionsPart00 singleElevenObstructionsPart01 (by decide) (by decide)
  rw [remainingObstructionTree_matches, ← h01] at ht
  have hFar : t ∈ farObstructions.indices := by
    have hAppend : farObstructions.indices = block_191_47533.indices ++ block_47533_121238.indices :=
      append_indices block_191_47533 block_47533_121238 (by decide) (by decide)
    rw [hAppend]
    rcases List.mem_append.mp ht with hLow | hMid
    · exact List.mem_append_left _ hLow
    · exact List.mem_append_right _
        (mem_append_indices_left singleElevenObstructionsPart02 block_71807_121238
          (by decide) (by decide) hMid)
  exact mem_append_indices_left farObstructions singleElevenObstructionsPart05 (by decide) (by decide) hFar

private theorem cover_6547_20547 : remainingHalfIndexCover 6547 14000 = true :=
  remaining_half_index_cover_join (start := 6547) (left := 7000) (right := 7000)
    (middle := 13547) (length := 14000) rfl rfl remaining_half_index_cover_part00 remaining_half_index_cover_part01

private theorem cover_20547_34547 : remainingHalfIndexCover 20547 14000 = true :=
  remaining_half_index_cover_join (start := 20547) (left := 7000) (right := 7000)
    (middle := 27547) (length := 14000) rfl rfl remaining_half_index_cover_part02 remaining_half_index_cover_part03

private theorem cover_6547_34547 : remainingHalfIndexCover 6547 28000 = true :=
  remaining_half_index_cover_join (start := 6547) (left := 14000) (right := 14000)
    (middle := 20547) (length := 28000) rfl rfl cover_6547_20547 cover_20547_34547

private theorem cover_34547_48547 : remainingHalfIndexCover 34547 14000 = true :=
  remaining_half_index_cover_join (start := 34547) (left := 7000) (right := 7000)
    (middle := 41547) (length := 14000) rfl rfl remaining_half_index_cover_part04 remaining_half_index_cover_part05

private theorem cover_48547_62634 : remainingHalfIndexCover 48547 14087 = true :=
  remaining_half_index_cover_join (start := 48547) (left := 7000) (right := 7087)
    (middle := 55547) (length := 14087) rfl rfl remaining_half_index_cover_part06 remaining_half_index_cover_part07

private theorem cover_34547_62634 : remainingHalfIndexCover 34547 28087 = true :=
  remaining_half_index_cover_join (start := 34547) (left := 14000) (right := 14087)
    (middle := 48547) (length := 28087) rfl rfl cover_34547_48547 cover_48547_62634

private theorem remaining_half_index_cover_all : remainingHalfIndexCover 6547 56087 = true :=
  remaining_half_index_cover_join (start := 6547) (left := 28000) (right := 28087)
    (middle := 34547) (length := 56087) rfl rfl cover_6547_34547 cover_34547_62634

/-- Every remaining single-factor half-index from 6547 through 62633 is in the catalog. -/
theorem mem_remaining_single_eleven_half_indices {t : ℕ}
    (hCand : t ∈ singleElevenFinalCandidates) (hLo : 6547 ≤ t) (hHi : t ≤ 62633) :
    t ∈ remainingSingleElevenHalfIndices := by
  obtain ⟨hExtended, hNotObstruction⟩ := Finset.mem_sdiff.mp hCand
  obtain ⟨hRefined, hExtra⟩ := Finset.mem_filter.mp hExtended
  obtain ⟨hOriginal, hNotOverlap⟩ := Finset.mem_sdiff.mp hRefined
  obtain ⟨hLower, hUpper, hOld⟩ :=
    mem_near_prime_eleven_half_candidates.mp (List.mem_toFinset.mp hOriginal)
  have hAllowed : singleElevenIndexAllowed t = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨hLower, hUpper⟩, hOld⟩
  have hRange : t ∈ List.range' 6547 56087 :=
    List.mem_range'_1.mpr ⟨hLo, Nat.lt_succ_of_le hHi⟩
  have hCheck := List.all_eq_true.mp remaining_half_index_cover_all t hRange
  simp only [remainingHalfIndexCoverCheck, hOld, hExtra, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hCheck
  rcases hCheck with (hDirect | hObstruction) | hCandidate
  · have hExcluded := remaining_direct_tree_subset (CoreTree.mem_of_contains hDirect)
    obtain ⟨row, hMem, hEq⟩ := List.mem_map.mp hExcluded
    have hRowAllowed : singleElevenIndexAllowed row.1 = true := hEq.symm ▸ hAllowed
    have hOverlap : t ∈ singleElevenDirectOverlap :=
      List.mem_map.mpr ⟨row, List.mem_filter.mpr ⟨hMem, hRowAllowed⟩, hEq⟩
    exact (hNotOverlap (List.mem_toFinset.mpr hOverlap)).elim
  · have hIndex := remaining_obstruction_tree_subset (CoreTree.mem_of_contains hObstruction)
    exact (hNotObstruction (List.mem_toFinset.mpr hIndex)).elim
  · have hIndex := CoreTree.mem_of_contains hCandidate
    rwa [remainingCandidatesTree_matches] at hIndex

#print axioms mem_remaining_single_eleven_half_indices

end OMA.Erdos1052Z11NineSingleElevenRemainingHalfIndexCoverage
