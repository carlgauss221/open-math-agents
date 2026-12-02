import Erdos1052Z11NearOneParentPrimeSeedRowsUpperSlices
import Erdos1052Z11NearCoreOnlyPrimeSeedsData

namespace OMA.Erdos1052Z11NearOneParentPrimeSeedRows

open OMA.Erdos1052Z11NearCoreOnlyPrimeSeedsData (all_of_take_and_drop)
open OMA.Erdos1052Z11NearOneParentCompositeElevenRowsData (oneParentCompositeElevenMultipliers)
open OMA.Erdos1052Z11NearOneParentPrimeSeedRowsData

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private def row14_mul000Parents : List ℕ := oneParentPrimeSeedParents 759499667166482

private theorem row14_mul000_parent_slice_0000 :
    ((row14_mul000Parents.drop 0).take 250).all (oneParentPrimeSeedParentCheck 759499667166482) = true := by
  decide +kernel

private theorem row14_mul000_parent_slice_0250 :
    ((row14_mul000Parents.drop 250).take 250).all (oneParentPrimeSeedParentCheck 759499667166482) = true := by
  decide +kernel

private theorem row14_mul000_parent_slice_0500 :
    ((row14_mul000Parents.drop 500).take 250).all (oneParentPrimeSeedParentCheck 759499667166482) = true := by
  decide +kernel

private theorem row14_mul000_parent_slice_0750 :
    (row14_mul000Parents.drop 750).all (oneParentPrimeSeedParentCheck 759499667166482) = true := by
  decide +kernel

private theorem row14_mul000_checked : oneParentPrimeSeedMultiplierCheck 759499667166482 = true := by
  apply one_parent_prime_seed_multiplier_check_of_parents
  have h0500 : (row14_mul000Parents.drop 500).all (oneParentPrimeSeedParentCheck 759499667166482) = true :=
    all_of_take_and_drop row14_mul000_parent_slice_0500 (by
      simpa only [List.drop_drop] using row14_mul000_parent_slice_0750)
  have h0250 : (row14_mul000Parents.drop 250).all (oneParentPrimeSeedParentCheck 759499667166482) = true :=
    all_of_take_and_drop row14_mul000_parent_slice_0250 (by
      simpa only [List.drop_drop] using h0500)
  have h0000 : (row14_mul000Parents.drop 0).all (oneParentPrimeSeedParentCheck 759499667166482) = true :=
    all_of_take_and_drop row14_mul000_parent_slice_0000 (by
      simpa only [List.drop_drop] using h0250)
  simpa only [List.drop_zero, row14_mul000Parents] using h0000

private theorem row14_multiplier_slice_0000 :
    (((oneParentCompositeElevenMultipliers 14).drop 0).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  have hMultiplier : (((oneParentCompositeElevenMultipliers 14).drop 0).take 1) = [759499667166482] := by
    decide +kernel
  simp only [hMultiplier, List.all_cons, List.all_nil, row14_mul000_checked, Bool.and_self]

private theorem row14_multiplier_slice_0001 :
    (((oneParentCompositeElevenMultipliers 14).drop 1).take 7).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

private theorem row14_multiplier_slice_0008 :
    ((oneParentCompositeElevenMultipliers 14).drop 8).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

theorem one_parent_prime_seed_row_14 : oneParentPrimeSeedRow 14 = true := by
  have h0001 : ((oneParentCompositeElevenMultipliers 14).drop 1).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row14_multiplier_slice_0001 (by
      simpa only [List.drop_drop] using row14_multiplier_slice_0008)
  have h0000 : ((oneParentCompositeElevenMultipliers 14).drop 0).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row14_multiplier_slice_0000 (by
      simpa only [List.drop_drop] using h0001)
  simpa only [List.drop_zero, oneParentPrimeSeedRow] using h0000

private def row16_mul000Parents : List ℕ := oneParentPrimeSeedParents 91899459727144322

private theorem row16_mul000_parent_slice_0000 :
    ((row16_mul000Parents.drop 0).take 250).all (oneParentPrimeSeedParentCheck 91899459727144322) = true := by
  decide +kernel

private theorem row16_mul000_parent_slice_0250 :
    ((row16_mul000Parents.drop 250).take 250).all (oneParentPrimeSeedParentCheck 91899459727144322) = true := by
  decide +kernel

private theorem row16_mul000_parent_slice_0500 :
    (row16_mul000Parents.drop 500).all (oneParentPrimeSeedParentCheck 91899459727144322) = true := by
  decide +kernel

private theorem row16_mul000_checked : oneParentPrimeSeedMultiplierCheck 91899459727144322 = true := by
  apply one_parent_prime_seed_multiplier_check_of_parents
  have h0250 : (row16_mul000Parents.drop 250).all (oneParentPrimeSeedParentCheck 91899459727144322) = true :=
    all_of_take_and_drop row16_mul000_parent_slice_0250 (by
      simpa only [List.drop_drop] using row16_mul000_parent_slice_0500)
  have h0000 : (row16_mul000Parents.drop 0).all (oneParentPrimeSeedParentCheck 91899459727144322) = true :=
    all_of_take_and_drop row16_mul000_parent_slice_0000 (by
      simpa only [List.drop_drop] using h0250)
  simpa only [List.drop_zero, row16_mul000Parents] using h0000

private theorem row16_multiplier_slice_0000 :
    (((oneParentCompositeElevenMultipliers 16).drop 0).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  have hMultiplier : (((oneParentCompositeElevenMultipliers 16).drop 0).take 1) = [91899459727144322] := by
    decide +kernel
  simp only [hMultiplier, List.all_cons, List.all_nil, row16_mul000_checked, Bool.and_self]

private theorem row16_multiplier_slice_0001 :
    ((oneParentCompositeElevenMultipliers 16).drop 1).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

theorem one_parent_prime_seed_row_16 : oneParentPrimeSeedRow 16 = true := by
  have h0000 : ((oneParentCompositeElevenMultipliers 16).drop 0).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row16_multiplier_slice_0000 (by
      simpa only [List.drop_drop] using row16_multiplier_slice_0001)
  simpa only [List.drop_zero, oneParentPrimeSeedRow] using h0000

private def row18_mul000Parents : List ℕ := oneParentPrimeSeedParents 11119834626984462962

private theorem row18_mul000_parent_slice_0000 :
    ((row18_mul000Parents.drop 0).take 250).all (oneParentPrimeSeedParentCheck 11119834626984462962) = true := by
  decide +kernel

private theorem row18_mul000_parent_slice_0250 :
    (row18_mul000Parents.drop 250).all (oneParentPrimeSeedParentCheck 11119834626984462962) = true := by
  decide +kernel

private theorem row18_mul000_checked : oneParentPrimeSeedMultiplierCheck 11119834626984462962 = true := by
  apply one_parent_prime_seed_multiplier_check_of_parents
  have h0000 : (row18_mul000Parents.drop 0).all (oneParentPrimeSeedParentCheck 11119834626984462962) = true :=
    all_of_take_and_drop row18_mul000_parent_slice_0000 (by
      simpa only [List.drop_drop] using row18_mul000_parent_slice_0250)
  simpa only [List.drop_zero, row18_mul000Parents] using h0000

private theorem row18_multiplier_slice_0000 :
    (((oneParentCompositeElevenMultipliers 18).drop 0).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  have hMultiplier : (((oneParentCompositeElevenMultipliers 18).drop 0).take 1) = [11119834626984462962] := by
    decide +kernel
  simp only [hMultiplier, List.all_cons, List.all_nil, row18_mul000_checked, Bool.and_self]

private theorem row18_multiplier_slice_0001 :
    ((oneParentCompositeElevenMultipliers 18).drop 1).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

theorem one_parent_prime_seed_row_18 : oneParentPrimeSeedRow 18 = true := by
  have h0000 : ((oneParentCompositeElevenMultipliers 18).drop 0).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row18_multiplier_slice_0000 (by
      simpa only [List.drop_drop] using row18_multiplier_slice_0001)
  simpa only [List.drop_zero, oneParentPrimeSeedRow] using h0000

private theorem row20_multiplier_slice_0000 :
    (((oneParentCompositeElevenMultipliers 20).drop 0).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

private theorem row20_multiplier_slice_0001 :
    ((oneParentCompositeElevenMultipliers 20).drop 1).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

theorem one_parent_prime_seed_row_20 : oneParentPrimeSeedRow 20 = true := by
  have h0000 : ((oneParentCompositeElevenMultipliers 20).drop 0).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row20_multiplier_slice_0000 (by
      simpa only [List.drop_drop] using row20_multiplier_slice_0001)
  simpa only [List.drop_zero, oneParentPrimeSeedRow] using h0000

private theorem row22_multiplier_slice_0000 :
    (((oneParentCompositeElevenMultipliers 22).drop 0).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

private theorem row22_multiplier_slice_0001 :
    ((oneParentCompositeElevenMultipliers 22).drop 1).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

theorem one_parent_prime_seed_row_22 : oneParentPrimeSeedRow 22 = true := by
  have h0000 : ((oneParentCompositeElevenMultipliers 22).drop 0).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row22_multiplier_slice_0000 (by
      simpa only [List.drop_drop] using row22_multiplier_slice_0001)
  simpa only [List.drop_zero, oneParentPrimeSeedRow] using h0000

private theorem row24_multiplier_slice_0000 :
    (((oneParentCompositeElevenMultipliers 24).drop 0).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

private theorem row24_multiplier_slice_0001 :
    ((oneParentCompositeElevenMultipliers 24).drop 1).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

theorem one_parent_prime_seed_row_24 : oneParentPrimeSeedRow 24 = true := by
  have h0000 : ((oneParentCompositeElevenMultipliers 24).drop 0).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row24_multiplier_slice_0000 (by
      simpa only [List.drop_drop] using row24_multiplier_slice_0001)
  simpa only [List.drop_zero, oneParentPrimeSeedRow] using h0000

private theorem row26_multiplier_slice_0000 :
    ((oneParentCompositeElevenMultipliers 26).drop 0).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

theorem one_parent_prime_seed_row_26 : oneParentPrimeSeedRow 26 = true := by
  simpa only [List.drop_zero, oneParentPrimeSeedRow] using row26_multiplier_slice_0000

private theorem row28_multiplier_slice_0000 :
    ((oneParentCompositeElevenMultipliers 28).drop 0).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

theorem one_parent_prime_seed_row_28 : oneParentPrimeSeedRow 28 = true := by
  simpa only [List.drop_zero, oneParentPrimeSeedRow] using row28_multiplier_slice_0000

private theorem row30_multiplier_slice_0000 :
    ((oneParentCompositeElevenMultipliers 30).drop 0).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

theorem one_parent_prime_seed_row_30 : oneParentPrimeSeedRow 30 = true := by
  simpa only [List.drop_zero, oneParentPrimeSeedRow] using row30_multiplier_slice_0000

private theorem row32_multiplier_slice_0000 :
    ((oneParentCompositeElevenMultipliers 32).drop 0).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

theorem one_parent_prime_seed_row_32 : oneParentPrimeSeedRow 32 = true := by
  simpa only [List.drop_zero, oneParentPrimeSeedRow] using row32_multiplier_slice_0000

private theorem row34_multiplier_slice_0000 :
    ((oneParentCompositeElevenMultipliers 34).drop 0).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

theorem one_parent_prime_seed_row_34 : oneParentPrimeSeedRow 34 = true := by
  simpa only [List.drop_zero, oneParentPrimeSeedRow] using row34_multiplier_slice_0000

private theorem row36_multiplier_slice_0000 :
    ((oneParentCompositeElevenMultipliers 36).drop 0).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

theorem one_parent_prime_seed_row_36 : oneParentPrimeSeedRow 36 = true := by
  simpa only [List.drop_zero, oneParentPrimeSeedRow] using row36_multiplier_slice_0000

private theorem row38_multiplier_slice_0000 :
    ((oneParentCompositeElevenMultipliers 38).drop 0).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

theorem one_parent_prime_seed_row_38 : oneParentPrimeSeedRow 38 = true := by
  simpa only [List.drop_zero, oneParentPrimeSeedRow] using row38_multiplier_slice_0000

private theorem row40_multiplier_slice_0000 :
    ((oneParentCompositeElevenMultipliers 40).drop 0).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

theorem one_parent_prime_seed_row_40 : oneParentPrimeSeedRow 40 = true := by
  simpa only [List.drop_zero, oneParentPrimeSeedRow] using row40_multiplier_slice_0000

private theorem row42_multiplier_slice_0000 :
    ((oneParentCompositeElevenMultipliers 42).drop 0).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

theorem one_parent_prime_seed_row_42 : oneParentPrimeSeedRow 42 = true := by
  simpa only [List.drop_zero, oneParentPrimeSeedRow] using row42_multiplier_slice_0000

end OMA.Erdos1052Z11NearOneParentPrimeSeedRows
