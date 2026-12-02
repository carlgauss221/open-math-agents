import Erdos1052Z11NearTwoParentPrimeSeedsRowsData
import Erdos1052Z11NearCoreOnlyPrimeSeedsData

namespace OMA.Erdos1052Z11NearTwoParentPrimeSeedsRows

open OMA.Erdos1052Z11NearCoreOnlyPrimeSeedsData (all_of_take_and_drop)
open OMA.Erdos1052Z11NearPrimeSeedsCheck (nearPrimeSeedsCheck)
open OMA.Erdos1052Z11NearTwoParentPrimeSeedsRowsData

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private def zeroHeadParents : List ℕ := (nearTwoParentPrimeSeedRowParents 0).take 14

private def zeroHeadValues000 : List ℕ :=
  ((zeroHeadParents.drop 0).take 1).flatMap (nearTwoParentPrimeSeedRowCandidates 0)

private theorem zeroHead_value_slice_000_000 :
    ((zeroHeadValues000.drop 0).take 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroHead_value_slice_000_048 :
    ((zeroHeadValues000.drop 48).take 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroHead_value_slice_000_096 :
    (zeroHeadValues000.drop 96).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroHead_parent_slice_000 :
    ((zeroHeadParents.drop 0).take 1).all (nearTwoParentPrimeSeedRowCheck 0) = true := by
  have h048 : (zeroHeadValues000.drop 48).all nearPrimeSeedsCheck = true :=
    all_of_take_and_drop zeroHead_value_slice_000_048 (by
      simpa only [List.drop_drop] using zeroHead_value_slice_000_096)
  have h000 : (zeroHeadValues000.drop 0).all nearPrimeSeedsCheck = true :=
    all_of_take_and_drop zeroHead_value_slice_000_000 (by
      simpa only [List.drop_drop] using h048)
  change ((zeroHeadParents.drop 0).take 1).all (fun p => (nearTwoParentPrimeSeedRowCandidates 0 p).all nearPrimeSeedsCheck) = true
  rw [← List.all_flatMap]
  change zeroHeadValues000.all nearPrimeSeedsCheck = true
  simpa only [List.drop_zero] using h000

private def zeroHeadValues001 : List ℕ :=
  ((zeroHeadParents.drop 1).take 1).flatMap (nearTwoParentPrimeSeedRowCandidates 0)

private theorem zeroHead_value_slice_001_000 :
    ((zeroHeadValues001.drop 0).take 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroHead_value_slice_001_048 :
    (zeroHeadValues001.drop 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroHead_parent_slice_001 :
    ((zeroHeadParents.drop 1).take 1).all (nearTwoParentPrimeSeedRowCheck 0) = true := by
  have h000 : (zeroHeadValues001.drop 0).all nearPrimeSeedsCheck = true :=
    all_of_take_and_drop zeroHead_value_slice_001_000 (by
      simpa only [List.drop_drop] using zeroHead_value_slice_001_048)
  change ((zeroHeadParents.drop 1).take 1).all (fun p => (nearTwoParentPrimeSeedRowCandidates 0 p).all nearPrimeSeedsCheck) = true
  rw [← List.all_flatMap]
  change zeroHeadValues001.all nearPrimeSeedsCheck = true
  simpa only [List.drop_zero] using h000

private def zeroHeadValues002 : List ℕ :=
  ((zeroHeadParents.drop 2).take 1).flatMap (nearTwoParentPrimeSeedRowCandidates 0)

private theorem zeroHead_value_slice_002_000 :
    ((zeroHeadValues002.drop 0).take 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroHead_value_slice_002_048 :
    (zeroHeadValues002.drop 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroHead_parent_slice_002 :
    ((zeroHeadParents.drop 2).take 1).all (nearTwoParentPrimeSeedRowCheck 0) = true := by
  have h000 : (zeroHeadValues002.drop 0).all nearPrimeSeedsCheck = true :=
    all_of_take_and_drop zeroHead_value_slice_002_000 (by
      simpa only [List.drop_drop] using zeroHead_value_slice_002_048)
  change ((zeroHeadParents.drop 2).take 1).all (fun p => (nearTwoParentPrimeSeedRowCandidates 0 p).all nearPrimeSeedsCheck) = true
  rw [← List.all_flatMap]
  change zeroHeadValues002.all nearPrimeSeedsCheck = true
  simpa only [List.drop_zero] using h000

private def zeroHeadValues003 : List ℕ :=
  ((zeroHeadParents.drop 3).take 1).flatMap (nearTwoParentPrimeSeedRowCandidates 0)

private theorem zeroHead_value_slice_003_000 :
    ((zeroHeadValues003.drop 0).take 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroHead_value_slice_003_048 :
    (zeroHeadValues003.drop 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroHead_parent_slice_003 :
    ((zeroHeadParents.drop 3).take 1).all (nearTwoParentPrimeSeedRowCheck 0) = true := by
  have h000 : (zeroHeadValues003.drop 0).all nearPrimeSeedsCheck = true :=
    all_of_take_and_drop zeroHead_value_slice_003_000 (by
      simpa only [List.drop_drop] using zeroHead_value_slice_003_048)
  change ((zeroHeadParents.drop 3).take 1).all (fun p => (nearTwoParentPrimeSeedRowCandidates 0 p).all nearPrimeSeedsCheck) = true
  rw [← List.all_flatMap]
  change zeroHeadValues003.all nearPrimeSeedsCheck = true
  simpa only [List.drop_zero] using h000

private theorem zeroHead_parent_slice_004 :
    ((zeroHeadParents.drop 4).take 1).all (nearTwoParentPrimeSeedRowCheck 0) = true := by
  decide +kernel

private def zeroHeadValues005 : List ℕ :=
  ((zeroHeadParents.drop 5).take 1).flatMap (nearTwoParentPrimeSeedRowCandidates 0)

private theorem zeroHead_value_slice_005_000 :
    ((zeroHeadValues005.drop 0).take 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroHead_value_slice_005_048 :
    (zeroHeadValues005.drop 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroHead_parent_slice_005 :
    ((zeroHeadParents.drop 5).take 1).all (nearTwoParentPrimeSeedRowCheck 0) = true := by
  have h000 : (zeroHeadValues005.drop 0).all nearPrimeSeedsCheck = true :=
    all_of_take_and_drop zeroHead_value_slice_005_000 (by
      simpa only [List.drop_drop] using zeroHead_value_slice_005_048)
  change ((zeroHeadParents.drop 5).take 1).all (fun p => (nearTwoParentPrimeSeedRowCandidates 0 p).all nearPrimeSeedsCheck) = true
  rw [← List.all_flatMap]
  change zeroHeadValues005.all nearPrimeSeedsCheck = true
  simpa only [List.drop_zero] using h000

private def zeroHeadValues006 : List ℕ :=
  ((zeroHeadParents.drop 6).take 1).flatMap (nearTwoParentPrimeSeedRowCandidates 0)

private theorem zeroHead_value_slice_006_000 :
    ((zeroHeadValues006.drop 0).take 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroHead_value_slice_006_048 :
    (zeroHeadValues006.drop 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroHead_parent_slice_006 :
    ((zeroHeadParents.drop 6).take 1).all (nearTwoParentPrimeSeedRowCheck 0) = true := by
  have h000 : (zeroHeadValues006.drop 0).all nearPrimeSeedsCheck = true :=
    all_of_take_and_drop zeroHead_value_slice_006_000 (by
      simpa only [List.drop_drop] using zeroHead_value_slice_006_048)
  change ((zeroHeadParents.drop 6).take 1).all (fun p => (nearTwoParentPrimeSeedRowCandidates 0 p).all nearPrimeSeedsCheck) = true
  rw [← List.all_flatMap]
  change zeroHeadValues006.all nearPrimeSeedsCheck = true
  simpa only [List.drop_zero] using h000

private def zeroHeadValues007 : List ℕ :=
  ((zeroHeadParents.drop 7).take 1).flatMap (nearTwoParentPrimeSeedRowCandidates 0)

private theorem zeroHead_value_slice_007_000 :
    ((zeroHeadValues007.drop 0).take 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroHead_value_slice_007_048 :
    (zeroHeadValues007.drop 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroHead_parent_slice_007 :
    ((zeroHeadParents.drop 7).take 1).all (nearTwoParentPrimeSeedRowCheck 0) = true := by
  have h000 : (zeroHeadValues007.drop 0).all nearPrimeSeedsCheck = true :=
    all_of_take_and_drop zeroHead_value_slice_007_000 (by
      simpa only [List.drop_drop] using zeroHead_value_slice_007_048)
  change ((zeroHeadParents.drop 7).take 1).all (fun p => (nearTwoParentPrimeSeedRowCandidates 0 p).all nearPrimeSeedsCheck) = true
  rw [← List.all_flatMap]
  change zeroHeadValues007.all nearPrimeSeedsCheck = true
  simpa only [List.drop_zero] using h000

private def zeroHeadValues008 : List ℕ :=
  ((zeroHeadParents.drop 8).take 1).flatMap (nearTwoParentPrimeSeedRowCandidates 0)

private theorem zeroHead_value_slice_008_000 :
    ((zeroHeadValues008.drop 0).take 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroHead_value_slice_008_048 :
    (zeroHeadValues008.drop 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroHead_parent_slice_008 :
    ((zeroHeadParents.drop 8).take 1).all (nearTwoParentPrimeSeedRowCheck 0) = true := by
  have h000 : (zeroHeadValues008.drop 0).all nearPrimeSeedsCheck = true :=
    all_of_take_and_drop zeroHead_value_slice_008_000 (by
      simpa only [List.drop_drop] using zeroHead_value_slice_008_048)
  change ((zeroHeadParents.drop 8).take 1).all (fun p => (nearTwoParentPrimeSeedRowCandidates 0 p).all nearPrimeSeedsCheck) = true
  rw [← List.all_flatMap]
  change zeroHeadValues008.all nearPrimeSeedsCheck = true
  simpa only [List.drop_zero] using h000

private def zeroHeadValues009 : List ℕ :=
  ((zeroHeadParents.drop 9).take 1).flatMap (nearTwoParentPrimeSeedRowCandidates 0)

private theorem zeroHead_value_slice_009_000 :
    ((zeroHeadValues009.drop 0).take 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroHead_value_slice_009_048 :
    (zeroHeadValues009.drop 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroHead_parent_slice_009 :
    ((zeroHeadParents.drop 9).take 1).all (nearTwoParentPrimeSeedRowCheck 0) = true := by
  have h000 : (zeroHeadValues009.drop 0).all nearPrimeSeedsCheck = true :=
    all_of_take_and_drop zeroHead_value_slice_009_000 (by
      simpa only [List.drop_drop] using zeroHead_value_slice_009_048)
  change ((zeroHeadParents.drop 9).take 1).all (fun p => (nearTwoParentPrimeSeedRowCandidates 0 p).all nearPrimeSeedsCheck) = true
  rw [← List.all_flatMap]
  change zeroHeadValues009.all nearPrimeSeedsCheck = true
  simpa only [List.drop_zero] using h000

private theorem zeroHead_parent_slice_010 :
    ((zeroHeadParents.drop 10).take 1).all (nearTwoParentPrimeSeedRowCheck 0) = true := by
  decide +kernel

private def zeroHeadValues011 : List ℕ :=
  ((zeroHeadParents.drop 11).take 2).flatMap (nearTwoParentPrimeSeedRowCandidates 0)

private theorem zeroHead_value_slice_011_000 :
    ((zeroHeadValues011.drop 0).take 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroHead_value_slice_011_048 :
    (zeroHeadValues011.drop 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroHead_parent_slice_011 :
    ((zeroHeadParents.drop 11).take 2).all (nearTwoParentPrimeSeedRowCheck 0) = true := by
  have h000 : (zeroHeadValues011.drop 0).all nearPrimeSeedsCheck = true :=
    all_of_take_and_drop zeroHead_value_slice_011_000 (by
      simpa only [List.drop_drop] using zeroHead_value_slice_011_048)
  change ((zeroHeadParents.drop 11).take 2).all (fun p => (nearTwoParentPrimeSeedRowCandidates 0 p).all nearPrimeSeedsCheck) = true
  rw [← List.all_flatMap]
  change zeroHeadValues011.all nearPrimeSeedsCheck = true
  simpa only [List.drop_zero] using h000

private def zeroHeadValues013 : List ℕ :=
  (zeroHeadParents.drop 13).flatMap (nearTwoParentPrimeSeedRowCandidates 0)

private theorem zeroHead_value_slice_013_000 :
    ((zeroHeadValues013.drop 0).take 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroHead_value_slice_013_048 :
    (zeroHeadValues013.drop 48).all nearPrimeSeedsCheck = true := by
  decide +kernel

private theorem zeroHead_parent_slice_013 :
    (zeroHeadParents.drop 13).all (nearTwoParentPrimeSeedRowCheck 0) = true := by
  have h000 : (zeroHeadValues013.drop 0).all nearPrimeSeedsCheck = true :=
    all_of_take_and_drop zeroHead_value_slice_013_000 (by
      simpa only [List.drop_drop] using zeroHead_value_slice_013_048)
  change (zeroHeadParents.drop 13).all (fun p => (nearTwoParentPrimeSeedRowCandidates 0 p).all nearPrimeSeedsCheck) = true
  rw [← List.all_flatMap]
  change zeroHeadValues013.all nearPrimeSeedsCheck = true
  simpa only [List.drop_zero] using h000

theorem near_two_parent_prime_seed_rows_zero_head :
    ((nearTwoParentPrimeSeedRowParents 0).take 14).all (nearTwoParentPrimeSeedRowCheck 0) = true := by
  have h011 : (zeroHeadParents.drop 11).all (nearTwoParentPrimeSeedRowCheck 0) = true :=
    all_of_take_and_drop zeroHead_parent_slice_011 (by
      simpa only [List.drop_drop] using zeroHead_parent_slice_013)
  have h010 : (zeroHeadParents.drop 10).all (nearTwoParentPrimeSeedRowCheck 0) = true :=
    all_of_take_and_drop zeroHead_parent_slice_010 (by
      simpa only [List.drop_drop] using h011)
  have h009 : (zeroHeadParents.drop 9).all (nearTwoParentPrimeSeedRowCheck 0) = true :=
    all_of_take_and_drop zeroHead_parent_slice_009 (by
      simpa only [List.drop_drop] using h010)
  have h008 : (zeroHeadParents.drop 8).all (nearTwoParentPrimeSeedRowCheck 0) = true :=
    all_of_take_and_drop zeroHead_parent_slice_008 (by
      simpa only [List.drop_drop] using h009)
  have h007 : (zeroHeadParents.drop 7).all (nearTwoParentPrimeSeedRowCheck 0) = true :=
    all_of_take_and_drop zeroHead_parent_slice_007 (by
      simpa only [List.drop_drop] using h008)
  have h006 : (zeroHeadParents.drop 6).all (nearTwoParentPrimeSeedRowCheck 0) = true :=
    all_of_take_and_drop zeroHead_parent_slice_006 (by
      simpa only [List.drop_drop] using h007)
  have h005 : (zeroHeadParents.drop 5).all (nearTwoParentPrimeSeedRowCheck 0) = true :=
    all_of_take_and_drop zeroHead_parent_slice_005 (by
      simpa only [List.drop_drop] using h006)
  have h004 : (zeroHeadParents.drop 4).all (nearTwoParentPrimeSeedRowCheck 0) = true :=
    all_of_take_and_drop zeroHead_parent_slice_004 (by
      simpa only [List.drop_drop] using h005)
  have h003 : (zeroHeadParents.drop 3).all (nearTwoParentPrimeSeedRowCheck 0) = true :=
    all_of_take_and_drop zeroHead_parent_slice_003 (by
      simpa only [List.drop_drop] using h004)
  have h002 : (zeroHeadParents.drop 2).all (nearTwoParentPrimeSeedRowCheck 0) = true :=
    all_of_take_and_drop zeroHead_parent_slice_002 (by
      simpa only [List.drop_drop] using h003)
  have h001 : (zeroHeadParents.drop 1).all (nearTwoParentPrimeSeedRowCheck 0) = true :=
    all_of_take_and_drop zeroHead_parent_slice_001 (by
      simpa only [List.drop_drop] using h002)
  have h000 : (zeroHeadParents.drop 0).all (nearTwoParentPrimeSeedRowCheck 0) = true :=
    all_of_take_and_drop zeroHead_parent_slice_000 (by
      simpa only [List.drop_drop] using h001)
  simpa only [List.drop_zero, zeroHeadParents] using h000

end OMA.Erdos1052Z11NearTwoParentPrimeSeedsRows
