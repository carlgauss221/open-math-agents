import Erdos1052Z11NearTwoParentPrimeSeedsRowsData
import Erdos1052Z11NearCoreOnlyPrimeSeedsData

namespace OMA.Erdos1052Z11NearTwoParentPrimeSeedsRows

open OMA.Erdos1052Z11NearCoreOnlyPrimeSeedsData (all_of_take_and_drop)
open OMA.Erdos1052Z11NearPrimeSeedsCheck (nearPrimeSeedsCheck)
open OMA.Erdos1052Z11NearTwoParentPrimeSeedsRowsData

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private def twoParents : List ℕ := nearTwoParentPrimeSeedRowParents 2

private def twoValues000 : List ℕ :=
  ((twoParents.drop 0).take 4).flatMap (nearTwoParentPrimeSeedRowCandidates 2)

private theorem two_value_slice_000_000 :
    ((twoValues000.drop 0).take 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem two_value_slice_000_048 :
    (twoValues000.drop 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem two_parent_slice_000 :
    ((twoParents.drop 0).take 4).all (nearTwoParentPrimeSeedRowCheck 2) = true := by
  have h000 : (twoValues000.drop 0).all nearPrimeSeedsCheck = true :=
    all_of_take_and_drop two_value_slice_000_000 (by
      simpa only [List.drop_drop] using two_value_slice_000_048)
  change ((twoParents.drop 0).take 4).all (fun p => (nearTwoParentPrimeSeedRowCandidates 2 p).all nearPrimeSeedsCheck) = true
  simpa only [List.drop_zero, twoValues000, List.all_flatMap] using h000

private def twoValues004 : List ℕ :=
  ((twoParents.drop 4).take 4).flatMap (nearTwoParentPrimeSeedRowCandidates 2)

private theorem two_value_slice_004_000 :
    ((twoValues004.drop 0).take 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem two_value_slice_004_048 :
    (twoValues004.drop 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem two_parent_slice_004 :
    ((twoParents.drop 4).take 4).all (nearTwoParentPrimeSeedRowCheck 2) = true := by
  have h000 : (twoValues004.drop 0).all nearPrimeSeedsCheck = true :=
    all_of_take_and_drop two_value_slice_004_000 (by
      simpa only [List.drop_drop] using two_value_slice_004_048)
  change ((twoParents.drop 4).take 4).all (fun p => (nearTwoParentPrimeSeedRowCandidates 2 p).all nearPrimeSeedsCheck) = true
  simpa only [List.drop_zero, twoValues004, List.all_flatMap] using h000

private def twoValues008 : List ℕ :=
  ((twoParents.drop 8).take 5).flatMap (nearTwoParentPrimeSeedRowCandidates 2)

private theorem two_value_slice_008_000 :
    ((twoValues008.drop 0).take 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem two_value_slice_008_048 :
    (twoValues008.drop 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem two_parent_slice_008 :
    ((twoParents.drop 8).take 5).all (nearTwoParentPrimeSeedRowCheck 2) = true := by
  have h000 : (twoValues008.drop 0).all nearPrimeSeedsCheck = true :=
    all_of_take_and_drop two_value_slice_008_000 (by
      simpa only [List.drop_drop] using two_value_slice_008_048)
  change ((twoParents.drop 8).take 5).all (fun p => (nearTwoParentPrimeSeedRowCandidates 2 p).all nearPrimeSeedsCheck) = true
  simpa only [List.drop_zero, twoValues008, List.all_flatMap] using h000

private def twoValues013 : List ℕ :=
  ((twoParents.drop 13).take 10).flatMap (nearTwoParentPrimeSeedRowCandidates 2)

private theorem two_value_slice_013_000 :
    ((twoValues013.drop 0).take 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem two_value_slice_013_048 :
    (twoValues013.drop 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem two_parent_slice_013 :
    ((twoParents.drop 13).take 10).all (nearTwoParentPrimeSeedRowCheck 2) = true := by
  have h000 : (twoValues013.drop 0).all nearPrimeSeedsCheck = true :=
    all_of_take_and_drop two_value_slice_013_000 (by
      simpa only [List.drop_drop] using two_value_slice_013_048)
  change ((twoParents.drop 13).take 10).all (fun p => (nearTwoParentPrimeSeedRowCandidates 2 p).all nearPrimeSeedsCheck) = true
  simpa only [List.drop_zero, twoValues013, List.all_flatMap] using h000

private theorem two_parent_slice_023 :
    (twoParents.drop 23).all (nearTwoParentPrimeSeedRowCheck 2) = true := by
  decide +kernel

theorem near_two_parent_prime_seed_rows_two :
    (nearTwoParentPrimeSeedRowParents 2).all (nearTwoParentPrimeSeedRowCheck 2) = true := by
  have h013 : (twoParents.drop 13).all (nearTwoParentPrimeSeedRowCheck 2) = true :=
    all_of_take_and_drop two_parent_slice_013 (by
      simpa only [List.drop_drop] using two_parent_slice_023)
  have h008 : (twoParents.drop 8).all (nearTwoParentPrimeSeedRowCheck 2) = true :=
    all_of_take_and_drop two_parent_slice_008 (by
      simpa only [List.drop_drop] using h013)
  have h004 : (twoParents.drop 4).all (nearTwoParentPrimeSeedRowCheck 2) = true :=
    all_of_take_and_drop two_parent_slice_004 (by
      simpa only [List.drop_drop] using h008)
  have h000 : (twoParents.drop 0).all (nearTwoParentPrimeSeedRowCheck 2) = true :=
    all_of_take_and_drop two_parent_slice_000 (by
      simpa only [List.drop_drop] using h004)
  simpa only [List.drop_zero, twoParents] using h000

private def fourParents : List ℕ := nearTwoParentPrimeSeedRowParents 4

private theorem four_parent_slice_000 :
    (fourParents.drop 0).all (nearTwoParentPrimeSeedRowCheck 4) = true := by
  decide +kernel

theorem near_two_parent_prime_seed_rows_four :
    (nearTwoParentPrimeSeedRowParents 4).all (nearTwoParentPrimeSeedRowCheck 4) = true := by
  simpa only [List.drop_zero, fourParents] using four_parent_slice_000

end OMA.Erdos1052Z11NearTwoParentPrimeSeedsRows
