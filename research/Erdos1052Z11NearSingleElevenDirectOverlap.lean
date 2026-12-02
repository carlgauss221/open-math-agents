import Erdos1052Z11NearElevenSmallDivisorData
import Erdos1052Z11NearPrimeElevenPeriodicIndexCheck
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSingleElevenDirectOverlap

open OMA.Erdos1052Z11NearElevenSmallDivisorBlocks (DivisorBlock)
open OMA.Erdos1052Z11NearElevenSmallDivisorData
open OMA.Erdos1052Z11NearPrimeElevenPeriodicIndexCheck (nearPrimeElevenIndexPass)

open private nearElevenSmallDivisorRowsLeftLeftLeft from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsLeftLeftRight from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsLeftLeft from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsLeftRightLeft from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsLeftRightRight from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsLeftRight from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsLeft from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsRightLeftLeft from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsRightLeftRight from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsRightLeft from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsRightRightLeft from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsRightRightRightRight from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsRightRightRight from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsRightRight from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsRight from Erdos1052Z11NearElevenSmallDivisorData

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

/-- The previously certified single-factor half-index predicate. -/
def singleElevenIndexAllowed (t : ℕ) : Bool :=
  decide (191 ≤ t ∧ t ≤ 124933) && nearPrimeElevenIndexPass t

/-- Direct divisor witnesses whose indices pass the earlier successor test. -/
def singleElevenDirectOverlap : List ℕ :=
  (nearElevenSmallDivisorRows.rows.filter (fun row => singleElevenIndexAllowed row.1)).map Prod.fst

private def overlapCount {lo hi count : ℕ} (block : DivisorBlock lo hi count) : ℕ :=
  (block.rows.filter (fun row => singleElevenIndexAllowed row.1)).length

private theorem overlapCount_append {lo mid hi m n : ℕ}
    (L : DivisorBlock lo mid m) (R : DivisorBlock mid hi n) (hL : lo ≤ mid) (hR : mid ≤ hi) :
    overlapCount (L.append R hL hR) = overlapCount L + overlapCount R := by
  simp only [overlapCount, DivisorBlock.append, List.filter_append, List.length_append]

private theorem count00 : overlapCount divisorRowsPart00 = 206 := by
  decide +kernel

private theorem count01 : overlapCount divisorRowsPart01 = 201 := by
  decide +kernel

private theorem count02 : overlapCount divisorRowsPart02 = 203 := by
  decide +kernel

private theorem count03 : overlapCount divisorRowsPart03 = 206 := by
  decide +kernel

private theorem count04 : overlapCount divisorRowsPart04 = 183 := by
  decide +kernel

private theorem count05 : overlapCount divisorRowsPart05 = 199 := by
  decide +kernel

private theorem count06 : overlapCount divisorRowsPart06 = 202 := by
  decide +kernel

private theorem count07 : overlapCount divisorRowsPart07 = 195 := by
  decide +kernel

private theorem count08 : overlapCount divisorRowsPart08 = 199 := by
  decide +kernel

private theorem count09 : overlapCount divisorRowsPart09 = 27 := by
  decide +kernel

private theorem count10 : overlapCount divisorRowsPart10 = 0 := by
  decide +kernel

private theorem count11 : overlapCount divisorRowsPart11 = 0 := by
  decide +kernel

private theorem count12 : overlapCount divisorRowsPart12 = 0 := by
  decide +kernel

private theorem count13 : overlapCount divisorRowsPart13 = 0 := by
  decide +kernel

private theorem count14 : overlapCount divisorRowsPart14 = 0 := by
  decide +kernel

private theorem count15 : overlapCount divisorRowsPart15 = 0 := by
  decide +kernel

private theorem count16 : overlapCount divisorRowsPart16 = 0 := by
  decide +kernel

private theorem total : overlapCount nearElevenSmallDivisorRows = 1821 := by
  simp only [nearElevenSmallDivisorRows, overlapCount_append,
    nearElevenSmallDivisorRowsLeftLeftLeft, nearElevenSmallDivisorRowsLeftLeftRight, nearElevenSmallDivisorRowsLeftLeft,
    nearElevenSmallDivisorRowsLeftRightLeft, nearElevenSmallDivisorRowsLeftRightRight, nearElevenSmallDivisorRowsLeftRight,
    nearElevenSmallDivisorRowsLeft, nearElevenSmallDivisorRowsRightLeftLeft, nearElevenSmallDivisorRowsRightLeftRight,
    nearElevenSmallDivisorRowsRightLeft, nearElevenSmallDivisorRowsRightRightLeft, nearElevenSmallDivisorRowsRightRightRightRight,
    nearElevenSmallDivisorRowsRightRightRight, nearElevenSmallDivisorRowsRightRight, nearElevenSmallDivisorRowsRight,
    count00, count01, count02,
    count03, count04, count05,
    count06, count07, count08,
    count09, count10, count11,
    count12, count13, count14,
    count15, count16]

theorem single_eleven_direct_overlap_length : singleElevenDirectOverlap.length = 1821 := by
  simpa only [singleElevenDirectOverlap, List.length_map, overlapCount] using total

theorem single_eleven_direct_overlap_nodup : singleElevenDirectOverlap.Nodup :=
  List.pairwise_map.mpr ((nearElevenSmallDivisorRows.ordered.filter _).imp ne_of_lt)

#print axioms single_eleven_direct_overlap_length
#print axioms single_eleven_direct_overlap_nodup

end OMA.Erdos1052Z11NearSingleElevenDirectOverlap
