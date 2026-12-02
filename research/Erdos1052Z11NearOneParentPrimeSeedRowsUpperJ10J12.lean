import Erdos1052Z11NearOneParentPrimeSeedRowsUpperSlices
import Erdos1052Z11NearCoreOnlyPrimeSeedsData

namespace OMA.Erdos1052Z11NearOneParentPrimeSeedRows

open OMA.Erdos1052Z11NearCoreOnlyPrimeSeedsData (all_of_take_and_drop)
open OMA.Erdos1052Z11NearOneParentCompositeElevenRowsData (oneParentCompositeElevenMultipliers)
open OMA.Erdos1052Z11NearOneParentPrimeSeedRowsData

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private def row10_mul000Parents : List ℕ := oneParentPrimeSeedParents 51874849202

private theorem row10_mul000_parent_slice_0000 :
    ((row10_mul000Parents.drop 0).take 250).all (oneParentPrimeSeedParentCheck 51874849202) = true := by
  decide +kernel

private theorem row10_mul000_parent_slice_0250 :
    ((row10_mul000Parents.drop 250).take 250).all (oneParentPrimeSeedParentCheck 51874849202) = true := by
  decide +kernel

private theorem row10_mul000_parent_slice_0500 :
    ((row10_mul000Parents.drop 500).take 250).all (oneParentPrimeSeedParentCheck 51874849202) = true := by
  decide +kernel

private theorem row10_mul000_parent_slice_0750 :
    ((row10_mul000Parents.drop 750).take 250).all (oneParentPrimeSeedParentCheck 51874849202) = true := by
  decide +kernel

private theorem row10_mul000_parent_slice_1000 :
    ((row10_mul000Parents.drop 1000).take 250).all (oneParentPrimeSeedParentCheck 51874849202) = true := by
  decide +kernel

private theorem row10_mul000_parent_slice_1250 :
    ((row10_mul000Parents.drop 1250).take 250).all (oneParentPrimeSeedParentCheck 51874849202) = true := by
  decide +kernel

private theorem row10_mul000_parent_slice_1500 :
    ((row10_mul000Parents.drop 1500).take 250).all (oneParentPrimeSeedParentCheck 51874849202) = true := by
  decide +kernel

private theorem row10_mul000_parent_slice_1750 :
    ((row10_mul000Parents.drop 1750).take 250).all (oneParentPrimeSeedParentCheck 51874849202) = true := by
  decide +kernel

private theorem row10_mul000_parent_slice_2000 :
    ((row10_mul000Parents.drop 2000).take 250).all (oneParentPrimeSeedParentCheck 51874849202) = true := by
  decide +kernel

private theorem row10_mul000_parent_slice_2250 :
    ((row10_mul000Parents.drop 2250).take 250).all (oneParentPrimeSeedParentCheck 51874849202) = true := by
  decide +kernel

private theorem row10_mul000_parent_slice_2500 :
    ((row10_mul000Parents.drop 2500).take 250).all (oneParentPrimeSeedParentCheck 51874849202) = true := by
  decide +kernel

private theorem row10_mul000_parent_slice_2750 :
    ((row10_mul000Parents.drop 2750).take 250).all (oneParentPrimeSeedParentCheck 51874849202) = true := by
  decide +kernel

private theorem row10_mul000_parent_slice_3000 :
    (row10_mul000Parents.drop 3000).all (oneParentPrimeSeedParentCheck 51874849202) = true := by
  decide +kernel

private theorem row10_mul000_checked : oneParentPrimeSeedMultiplierCheck 51874849202 = true := by
  apply one_parent_prime_seed_multiplier_check_of_parents
  have h2750 : (row10_mul000Parents.drop 2750).all (oneParentPrimeSeedParentCheck 51874849202) = true :=
    all_of_take_and_drop row10_mul000_parent_slice_2750 (by
      simpa only [List.drop_drop] using row10_mul000_parent_slice_3000)
  have h2500 : (row10_mul000Parents.drop 2500).all (oneParentPrimeSeedParentCheck 51874849202) = true :=
    all_of_take_and_drop row10_mul000_parent_slice_2500 (by
      simpa only [List.drop_drop] using h2750)
  have h2250 : (row10_mul000Parents.drop 2250).all (oneParentPrimeSeedParentCheck 51874849202) = true :=
    all_of_take_and_drop row10_mul000_parent_slice_2250 (by
      simpa only [List.drop_drop] using h2500)
  have h2000 : (row10_mul000Parents.drop 2000).all (oneParentPrimeSeedParentCheck 51874849202) = true :=
    all_of_take_and_drop row10_mul000_parent_slice_2000 (by
      simpa only [List.drop_drop] using h2250)
  have h1750 : (row10_mul000Parents.drop 1750).all (oneParentPrimeSeedParentCheck 51874849202) = true :=
    all_of_take_and_drop row10_mul000_parent_slice_1750 (by
      simpa only [List.drop_drop] using h2000)
  have h1500 : (row10_mul000Parents.drop 1500).all (oneParentPrimeSeedParentCheck 51874849202) = true :=
    all_of_take_and_drop row10_mul000_parent_slice_1500 (by
      simpa only [List.drop_drop] using h1750)
  have h1250 : (row10_mul000Parents.drop 1250).all (oneParentPrimeSeedParentCheck 51874849202) = true :=
    all_of_take_and_drop row10_mul000_parent_slice_1250 (by
      simpa only [List.drop_drop] using h1500)
  have h1000 : (row10_mul000Parents.drop 1000).all (oneParentPrimeSeedParentCheck 51874849202) = true :=
    all_of_take_and_drop row10_mul000_parent_slice_1000 (by
      simpa only [List.drop_drop] using h1250)
  have h0750 : (row10_mul000Parents.drop 750).all (oneParentPrimeSeedParentCheck 51874849202) = true :=
    all_of_take_and_drop row10_mul000_parent_slice_0750 (by
      simpa only [List.drop_drop] using h1000)
  have h0500 : (row10_mul000Parents.drop 500).all (oneParentPrimeSeedParentCheck 51874849202) = true :=
    all_of_take_and_drop row10_mul000_parent_slice_0500 (by
      simpa only [List.drop_drop] using h0750)
  have h0250 : (row10_mul000Parents.drop 250).all (oneParentPrimeSeedParentCheck 51874849202) = true :=
    all_of_take_and_drop row10_mul000_parent_slice_0250 (by
      simpa only [List.drop_drop] using h0500)
  have h0000 : (row10_mul000Parents.drop 0).all (oneParentPrimeSeedParentCheck 51874849202) = true :=
    all_of_take_and_drop row10_mul000_parent_slice_0000 (by
      simpa only [List.drop_drop] using h0250)
  simpa only [List.drop_zero, row10_mul000Parents] using h0000

private theorem row10_multiplier_slice_0000 :
    (((oneParentCompositeElevenMultipliers 10).drop 0).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  have hMultiplier : (((oneParentCompositeElevenMultipliers 10).drop 0).take 1) = [51874849202] := by
    decide +kernel
  simp only [hMultiplier, List.all_cons, List.all_nil, row10_mul000_checked, Bool.and_self]

private theorem row10_multiplier_slice_0001 :
    (((oneParentCompositeElevenMultipliers 10).drop 1).take 5).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

private theorem row10_multiplier_slice_0006 :
    (((oneParentCompositeElevenMultipliers 10).drop 6).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

private theorem row10_multiplier_slice_0007 :
    (((oneParentCompositeElevenMultipliers 10).drop 7).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

private def row10_mul008Parents : List ℕ := oneParentPrimeSeedParents 135810642217312768574

private theorem row10_mul008_parent_slice_0000 :
    ((row10_mul008Parents.drop 0).take 179).all (oneParentPrimeSeedParentCheck 135810642217312768574) = true := by
  decide +kernel

private theorem row10_mul008_parent_slice_0179 :
    (row10_mul008Parents.drop 179).all (oneParentPrimeSeedParentCheck 135810642217312768574) = true := by
  decide +kernel

private theorem row10_mul008_checked : oneParentPrimeSeedMultiplierCheck 135810642217312768574 = true := by
  apply one_parent_prime_seed_multiplier_check_of_parents
  have h0000 : (row10_mul008Parents.drop 0).all (oneParentPrimeSeedParentCheck 135810642217312768574) = true :=
    all_of_take_and_drop row10_mul008_parent_slice_0000 (by
      simpa only [List.drop_drop] using row10_mul008_parent_slice_0179)
  simpa only [List.drop_zero, row10_mul008Parents] using h0000

private theorem row10_multiplier_slice_0008 :
    (((oneParentCompositeElevenMultipliers 10).drop 8).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  have hMultiplier : (((oneParentCompositeElevenMultipliers 10).drop 8).take 1) = [135810642217312768574] := by
    decide +kernel
  simp only [hMultiplier, List.all_cons, List.all_nil, row10_mul008_checked, Bool.and_self]

private theorem row10_multiplier_slice_0009 :
    (((oneParentCompositeElevenMultipliers 10).drop 9).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

private theorem row10_multiplier_slice_0010 :
    (((oneParentCompositeElevenMultipliers 10).drop 10).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

private theorem row10_multiplier_slice_0011 :
    (((oneParentCompositeElevenMultipliers 10).drop 11).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

private theorem row10_multiplier_slice_0012 :
    (((oneParentCompositeElevenMultipliers 10).drop 12).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

private theorem row10_multiplier_slice_0013 :
    ((oneParentCompositeElevenMultipliers 10).drop 13).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

theorem one_parent_prime_seed_row_10 : oneParentPrimeSeedRow 10 = true := by
  have h0012 : ((oneParentCompositeElevenMultipliers 10).drop 12).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row10_multiplier_slice_0012 (by
      simpa only [List.drop_drop] using row10_multiplier_slice_0013)
  have h0011 : ((oneParentCompositeElevenMultipliers 10).drop 11).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row10_multiplier_slice_0011 (by
      simpa only [List.drop_drop] using h0012)
  have h0010 : ((oneParentCompositeElevenMultipliers 10).drop 10).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row10_multiplier_slice_0010 (by
      simpa only [List.drop_drop] using h0011)
  have h0009 : ((oneParentCompositeElevenMultipliers 10).drop 9).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row10_multiplier_slice_0009 (by
      simpa only [List.drop_drop] using h0010)
  have h0008 : ((oneParentCompositeElevenMultipliers 10).drop 8).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row10_multiplier_slice_0008 (by
      simpa only [List.drop_drop] using h0009)
  have h0007 : ((oneParentCompositeElevenMultipliers 10).drop 7).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row10_multiplier_slice_0007 (by
      simpa only [List.drop_drop] using h0008)
  have h0006 : ((oneParentCompositeElevenMultipliers 10).drop 6).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row10_multiplier_slice_0006 (by
      simpa only [List.drop_drop] using h0007)
  have h0001 : ((oneParentCompositeElevenMultipliers 10).drop 1).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row10_multiplier_slice_0001 (by
      simpa only [List.drop_drop] using h0006)
  have h0000 : ((oneParentCompositeElevenMultipliers 10).drop 0).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row10_multiplier_slice_0000 (by
      simpa only [List.drop_drop] using h0001)
  simpa only [List.drop_zero, oneParentPrimeSeedRow] using h0000

private def row12_mul000Parents : List ℕ := oneParentPrimeSeedParents 6276856753442

private theorem row12_mul000_parent_slice_0000 :
    ((row12_mul000Parents.drop 0).take 250).all (oneParentPrimeSeedParentCheck 6276856753442) = true := by
  decide +kernel

private theorem row12_mul000_parent_slice_0250 :
    ((row12_mul000Parents.drop 250).take 250).all (oneParentPrimeSeedParentCheck 6276856753442) = true := by
  decide +kernel

private theorem row12_mul000_parent_slice_0500 :
    ((row12_mul000Parents.drop 500).take 236).all (oneParentPrimeSeedParentCheck 6276856753442) = true := by
  decide +kernel

private theorem row12_mul000_parent_slice_0736 :
    ((row12_mul000Parents.drop 736).take 250).all (oneParentPrimeSeedParentCheck 6276856753442) = true := by
  decide +kernel

private theorem row12_mul000_parent_slice_0986 :
    ((row12_mul000Parents.drop 986).take 250).all (oneParentPrimeSeedParentCheck 6276856753442) = true := by
  decide +kernel

private theorem row12_mul000_parent_slice_1236 :
    ((row12_mul000Parents.drop 1236).take 250).all (oneParentPrimeSeedParentCheck 6276856753442) = true := by
  decide +kernel

private theorem row12_mul000_parent_slice_1486 :
    ((row12_mul000Parents.drop 1486).take 250).all (oneParentPrimeSeedParentCheck 6276856753442) = true := by
  decide +kernel

private theorem row12_mul000_parent_slice_1736 :
    (row12_mul000Parents.drop 1736).all (oneParentPrimeSeedParentCheck 6276856753442) = true := by
  decide +kernel

private theorem row12_mul000_checked : oneParentPrimeSeedMultiplierCheck 6276856753442 = true := by
  apply one_parent_prime_seed_multiplier_check_of_parents
  have h1486 : (row12_mul000Parents.drop 1486).all (oneParentPrimeSeedParentCheck 6276856753442) = true :=
    all_of_take_and_drop row12_mul000_parent_slice_1486 (by
      simpa only [List.drop_drop] using row12_mul000_parent_slice_1736)
  have h1236 : (row12_mul000Parents.drop 1236).all (oneParentPrimeSeedParentCheck 6276856753442) = true :=
    all_of_take_and_drop row12_mul000_parent_slice_1236 (by
      simpa only [List.drop_drop] using h1486)
  have h0986 : (row12_mul000Parents.drop 986).all (oneParentPrimeSeedParentCheck 6276856753442) = true :=
    all_of_take_and_drop row12_mul000_parent_slice_0986 (by
      simpa only [List.drop_drop] using h1236)
  have h0736 : (row12_mul000Parents.drop 736).all (oneParentPrimeSeedParentCheck 6276856753442) = true :=
    all_of_take_and_drop row12_mul000_parent_slice_0736 (by
      simpa only [List.drop_drop] using h0986)
  have h0500 : (row12_mul000Parents.drop 500).all (oneParentPrimeSeedParentCheck 6276856753442) = true :=
    all_of_take_and_drop row12_mul000_parent_slice_0500 (by
      simpa only [List.drop_drop] using h0736)
  have h0250 : (row12_mul000Parents.drop 250).all (oneParentPrimeSeedParentCheck 6276856753442) = true :=
    all_of_take_and_drop row12_mul000_parent_slice_0250 (by
      simpa only [List.drop_drop] using h0500)
  have h0000 : (row12_mul000Parents.drop 0).all (oneParentPrimeSeedParentCheck 6276856753442) = true :=
    all_of_take_and_drop row12_mul000_parent_slice_0000 (by
      simpa only [List.drop_drop] using h0250)
  simpa only [List.drop_zero, row12_mul000Parents] using h0000

private theorem row12_multiplier_slice_0000 :
    (((oneParentCompositeElevenMultipliers 12).drop 0).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  have hMultiplier : (((oneParentCompositeElevenMultipliers 12).drop 0).take 1) = [6276856753442] := by
    decide +kernel
  simp only [hMultiplier, List.all_cons, List.all_nil, row12_mul000_checked, Bool.and_self]

private theorem row12_multiplier_slice_0001 :
    (((oneParentCompositeElevenMultipliers 12).drop 1).take 6).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

private theorem row12_multiplier_slice_0007 :
    (((oneParentCompositeElevenMultipliers 12).drop 7).take 3).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

private theorem row12_multiplier_slice_0010 :
    (((oneParentCompositeElevenMultipliers 12).drop 10).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

private theorem row12_multiplier_slice_0011 :
    ((oneParentCompositeElevenMultipliers 12).drop 11).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

theorem one_parent_prime_seed_row_12 : oneParentPrimeSeedRow 12 = true := by
  have h0010 : ((oneParentCompositeElevenMultipliers 12).drop 10).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row12_multiplier_slice_0010 (by
      simpa only [List.drop_drop] using row12_multiplier_slice_0011)
  have h0007 : ((oneParentCompositeElevenMultipliers 12).drop 7).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row12_multiplier_slice_0007 (by
      simpa only [List.drop_drop] using h0010)
  have h0001 : ((oneParentCompositeElevenMultipliers 12).drop 1).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row12_multiplier_slice_0001 (by
      simpa only [List.drop_drop] using h0007)
  have h0000 : ((oneParentCompositeElevenMultipliers 12).drop 0).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row12_multiplier_slice_0000 (by
      simpa only [List.drop_drop] using h0001)
  simpa only [List.drop_zero, oneParentPrimeSeedRow] using h0000

end OMA.Erdos1052Z11NearOneParentPrimeSeedRows
