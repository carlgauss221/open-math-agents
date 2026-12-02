import Erdos1052Z11NearTwoParentPrimeSeedsRowsData
import Erdos1052Z11NearCoreOnlyPrimeSeedsData

namespace OMA.Erdos1052Z11NearTwoParentPrimeSeedsRows

open OMA.Erdos1052Z11NearCoreOnlyPrimeSeedsData (all_of_take_and_drop)
open OMA.Erdos1052Z11NearPrimeSeedsCheck (nearPrimeSeedsCheck)
open OMA.Erdos1052Z11NearTwoParentPrimeSeedsRowsData

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private def zeroTailParents : List ℕ := (nearTwoParentPrimeSeedRowParents 0).drop 14

private def zeroTailValues000 : List ℕ :=
  ((zeroTailParents.drop 0).take 2).flatMap (nearTwoParentPrimeSeedRowCandidates 0)

private theorem zeroTail_value_slice_000_000 :
    ((zeroTailValues000.drop 0).take 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroTail_value_slice_000_048 :
    (zeroTailValues000.drop 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroTail_parent_slice_000 :
    ((zeroTailParents.drop 0).take 2).all (nearTwoParentPrimeSeedRowCheck 0) = true := by
  have h000 : (zeroTailValues000.drop 0).all nearPrimeSeedsCheck = true :=
    all_of_take_and_drop zeroTail_value_slice_000_000 (by
      simpa only [List.drop_drop] using zeroTail_value_slice_000_048)
  change ((zeroTailParents.drop 0).take 2).all (fun p => (nearTwoParentPrimeSeedRowCandidates 0 p).all nearPrimeSeedsCheck) = true
  simpa only [List.drop_zero, zeroTailValues000, List.all_flatMap] using h000

private def zeroTailValues002 : List ℕ :=
  ((zeroTailParents.drop 2).take 2).flatMap (nearTwoParentPrimeSeedRowCandidates 0)

private theorem zeroTail_value_slice_002_000 :
    ((zeroTailValues002.drop 0).take 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroTail_value_slice_002_048 :
    (zeroTailValues002.drop 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroTail_parent_slice_002 :
    ((zeroTailParents.drop 2).take 2).all (nearTwoParentPrimeSeedRowCheck 0) = true := by
  have h000 : (zeroTailValues002.drop 0).all nearPrimeSeedsCheck = true :=
    all_of_take_and_drop zeroTail_value_slice_002_000 (by
      simpa only [List.drop_drop] using zeroTail_value_slice_002_048)
  change ((zeroTailParents.drop 2).take 2).all (fun p => (nearTwoParentPrimeSeedRowCandidates 0 p).all nearPrimeSeedsCheck) = true
  simpa only [List.drop_zero, zeroTailValues002, List.all_flatMap] using h000

private def zeroTailValues004 : List ℕ :=
  ((zeroTailParents.drop 4).take 3).flatMap (nearTwoParentPrimeSeedRowCandidates 0)

private theorem zeroTail_value_slice_004_000 :
    ((zeroTailValues004.drop 0).take 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroTail_value_slice_004_048 :
    (zeroTailValues004.drop 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroTail_parent_slice_004 :
    ((zeroTailParents.drop 4).take 3).all (nearTwoParentPrimeSeedRowCheck 0) = true := by
  have h000 : (zeroTailValues004.drop 0).all nearPrimeSeedsCheck = true :=
    all_of_take_and_drop zeroTail_value_slice_004_000 (by
      simpa only [List.drop_drop] using zeroTail_value_slice_004_048)
  change ((zeroTailParents.drop 4).take 3).all (fun p => (nearTwoParentPrimeSeedRowCandidates 0 p).all nearPrimeSeedsCheck) = true
  simpa only [List.drop_zero, zeroTailValues004, List.all_flatMap] using h000

private def zeroTailValues007 : List ℕ :=
  ((zeroTailParents.drop 7).take 3).flatMap (nearTwoParentPrimeSeedRowCandidates 0)

private theorem zeroTail_value_slice_007_000 :
    ((zeroTailValues007.drop 0).take 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroTail_value_slice_007_048 :
    (zeroTailValues007.drop 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroTail_parent_slice_007 :
    ((zeroTailParents.drop 7).take 3).all (nearTwoParentPrimeSeedRowCheck 0) = true := by
  have h000 : (zeroTailValues007.drop 0).all nearPrimeSeedsCheck = true :=
    all_of_take_and_drop zeroTail_value_slice_007_000 (by
      simpa only [List.drop_drop] using zeroTail_value_slice_007_048)
  change ((zeroTailParents.drop 7).take 3).all (fun p => (nearTwoParentPrimeSeedRowCandidates 0 p).all nearPrimeSeedsCheck) = true
  simpa only [List.drop_zero, zeroTailValues007, List.all_flatMap] using h000

private def zeroTailValues010 : List ℕ :=
  ((zeroTailParents.drop 10).take 3).flatMap (nearTwoParentPrimeSeedRowCandidates 0)

private theorem zeroTail_value_slice_010_000 :
    ((zeroTailValues010.drop 0).take 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroTail_value_slice_010_048 :
    (zeroTailValues010.drop 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroTail_parent_slice_010 :
    ((zeroTailParents.drop 10).take 3).all (nearTwoParentPrimeSeedRowCheck 0) = true := by
  have h000 : (zeroTailValues010.drop 0).all nearPrimeSeedsCheck = true :=
    all_of_take_and_drop zeroTail_value_slice_010_000 (by
      simpa only [List.drop_drop] using zeroTail_value_slice_010_048)
  change ((zeroTailParents.drop 10).take 3).all (fun p => (nearTwoParentPrimeSeedRowCandidates 0 p).all nearPrimeSeedsCheck) = true
  simpa only [List.drop_zero, zeroTailValues010, List.all_flatMap] using h000

private def zeroTailValues013 : List ℕ :=
  ((zeroTailParents.drop 13).take 3).flatMap (nearTwoParentPrimeSeedRowCandidates 0)

private theorem zeroTail_value_slice_013_000 :
    ((zeroTailValues013.drop 0).take 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroTail_value_slice_013_048 :
    (zeroTailValues013.drop 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroTail_parent_slice_013 :
    ((zeroTailParents.drop 13).take 3).all (nearTwoParentPrimeSeedRowCheck 0) = true := by
  have h000 : (zeroTailValues013.drop 0).all nearPrimeSeedsCheck = true :=
    all_of_take_and_drop zeroTail_value_slice_013_000 (by
      simpa only [List.drop_drop] using zeroTail_value_slice_013_048)
  change ((zeroTailParents.drop 13).take 3).all (fun p => (nearTwoParentPrimeSeedRowCandidates 0 p).all nearPrimeSeedsCheck) = true
  simpa only [List.drop_zero, zeroTailValues013, List.all_flatMap] using h000

private def zeroTailValues016 : List ℕ :=
  ((zeroTailParents.drop 16).take 3).flatMap (nearTwoParentPrimeSeedRowCandidates 0)

private theorem zeroTail_value_slice_016_000 :
    ((zeroTailValues016.drop 0).take 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroTail_value_slice_016_048 :
    (zeroTailValues016.drop 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroTail_parent_slice_016 :
    ((zeroTailParents.drop 16).take 3).all (nearTwoParentPrimeSeedRowCheck 0) = true := by
  have h000 : (zeroTailValues016.drop 0).all nearPrimeSeedsCheck = true :=
    all_of_take_and_drop zeroTail_value_slice_016_000 (by
      simpa only [List.drop_drop] using zeroTail_value_slice_016_048)
  change ((zeroTailParents.drop 16).take 3).all (fun p => (nearTwoParentPrimeSeedRowCandidates 0 p).all nearPrimeSeedsCheck) = true
  simpa only [List.drop_zero, zeroTailValues016, List.all_flatMap] using h000

private def zeroTailValues019 : List ℕ :=
  ((zeroTailParents.drop 19).take 5).flatMap (nearTwoParentPrimeSeedRowCandidates 0)

private theorem zeroTail_value_slice_019_000 :
    ((zeroTailValues019.drop 0).take 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroTail_value_slice_019_048 :
    (zeroTailValues019.drop 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroTail_parent_slice_019 :
    ((zeroTailParents.drop 19).take 5).all (nearTwoParentPrimeSeedRowCheck 0) = true := by
  have h000 : (zeroTailValues019.drop 0).all nearPrimeSeedsCheck = true :=
    all_of_take_and_drop zeroTail_value_slice_019_000 (by
      simpa only [List.drop_drop] using zeroTail_value_slice_019_048)
  change ((zeroTailParents.drop 19).take 5).all (fun p => (nearTwoParentPrimeSeedRowCandidates 0 p).all nearPrimeSeedsCheck) = true
  simpa only [List.drop_zero, zeroTailValues019, List.all_flatMap] using h000

private def zeroTailValues024 : List ℕ :=
  ((zeroTailParents.drop 24).take 5).flatMap (nearTwoParentPrimeSeedRowCandidates 0)

private theorem zeroTail_value_slice_024_000 :
    ((zeroTailValues024.drop 0).take 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroTail_value_slice_024_048 :
    (zeroTailValues024.drop 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroTail_parent_slice_024 :
    ((zeroTailParents.drop 24).take 5).all (nearTwoParentPrimeSeedRowCheck 0) = true := by
  have h000 : (zeroTailValues024.drop 0).all nearPrimeSeedsCheck = true :=
    all_of_take_and_drop zeroTail_value_slice_024_000 (by
      simpa only [List.drop_drop] using zeroTail_value_slice_024_048)
  change ((zeroTailParents.drop 24).take 5).all (fun p => (nearTwoParentPrimeSeedRowCandidates 0 p).all nearPrimeSeedsCheck) = true
  simpa only [List.drop_zero, zeroTailValues024, List.all_flatMap] using h000

private def zeroTailValues029 : List ℕ :=
  (zeroTailParents.drop 29).flatMap (nearTwoParentPrimeSeedRowCandidates 0)

private theorem zeroTail_value_slice_029_000 :
    ((zeroTailValues029.drop 0).take 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroTail_value_slice_029_048 :
    (zeroTailValues029.drop 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroTail_parent_slice_029 :
    (zeroTailParents.drop 29).all (nearTwoParentPrimeSeedRowCheck 0) = true := by
  have h000 : (zeroTailValues029.drop 0).all nearPrimeSeedsCheck = true :=
    all_of_take_and_drop zeroTail_value_slice_029_000 (by
      simpa only [List.drop_drop] using zeroTail_value_slice_029_048)
  change (zeroTailParents.drop 29).all (fun p => (nearTwoParentPrimeSeedRowCandidates 0 p).all nearPrimeSeedsCheck) = true
  simpa only [List.drop_zero, zeroTailValues029, List.all_flatMap] using h000

theorem near_two_parent_prime_seed_rows_zero_tail :
    ((nearTwoParentPrimeSeedRowParents 0).drop 14).all (nearTwoParentPrimeSeedRowCheck 0) = true := by
  have h024 : (zeroTailParents.drop 24).all (nearTwoParentPrimeSeedRowCheck 0) = true :=
    all_of_take_and_drop zeroTail_parent_slice_024 (by
      simpa only [List.drop_drop] using zeroTail_parent_slice_029)
  have h019 : (zeroTailParents.drop 19).all (nearTwoParentPrimeSeedRowCheck 0) = true :=
    all_of_take_and_drop zeroTail_parent_slice_019 (by
      simpa only [List.drop_drop] using h024)
  have h016 : (zeroTailParents.drop 16).all (nearTwoParentPrimeSeedRowCheck 0) = true :=
    all_of_take_and_drop zeroTail_parent_slice_016 (by
      simpa only [List.drop_drop] using h019)
  have h013 : (zeroTailParents.drop 13).all (nearTwoParentPrimeSeedRowCheck 0) = true :=
    all_of_take_and_drop zeroTail_parent_slice_013 (by
      simpa only [List.drop_drop] using h016)
  have h010 : (zeroTailParents.drop 10).all (nearTwoParentPrimeSeedRowCheck 0) = true :=
    all_of_take_and_drop zeroTail_parent_slice_010 (by
      simpa only [List.drop_drop] using h013)
  have h007 : (zeroTailParents.drop 7).all (nearTwoParentPrimeSeedRowCheck 0) = true :=
    all_of_take_and_drop zeroTail_parent_slice_007 (by
      simpa only [List.drop_drop] using h010)
  have h004 : (zeroTailParents.drop 4).all (nearTwoParentPrimeSeedRowCheck 0) = true :=
    all_of_take_and_drop zeroTail_parent_slice_004 (by
      simpa only [List.drop_drop] using h007)
  have h002 : (zeroTailParents.drop 2).all (nearTwoParentPrimeSeedRowCheck 0) = true :=
    all_of_take_and_drop zeroTail_parent_slice_002 (by
      simpa only [List.drop_drop] using h004)
  have h000 : (zeroTailParents.drop 0).all (nearTwoParentPrimeSeedRowCheck 0) = true :=
    all_of_take_and_drop zeroTail_parent_slice_000 (by
      simpa only [List.drop_drop] using h002)
  simpa only [List.drop_zero, zeroTailParents] using h000

end OMA.Erdos1052Z11NearTwoParentPrimeSeedsRows
