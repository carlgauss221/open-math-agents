import Erdos1052Z11NearOneParentPrimeSeedRowsUpperSlices
import Erdos1052Z11NearCoreOnlyPrimeSeedsData

namespace OMA.Erdos1052Z11NearOneParentPrimeSeedRows

open OMA.Erdos1052Z11NearCoreOnlyPrimeSeedsData (all_of_take_and_drop)
open OMA.Erdos1052Z11NearOneParentCompositeElevenRowsData (oneParentCompositeElevenMultipliers)
open OMA.Erdos1052Z11NearOneParentPrimeSeedRowsData

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private def row08_mul000Parents : List ℕ := oneParentPrimeSeedParents 428717762

private theorem row08_mul000_parent_slice_0000 :
    ((row08_mul000Parents.drop 0).take 250).all (oneParentPrimeSeedParentCheck 428717762) = true := by
  decide +kernel

private theorem row08_mul000_parent_slice_0250 :
    ((row08_mul000Parents.drop 250).take 250).all (oneParentPrimeSeedParentCheck 428717762) = true := by
  decide +kernel

private theorem row08_mul000_parent_slice_0500 :
    ((row08_mul000Parents.drop 500).take 227).all (oneParentPrimeSeedParentCheck 428717762) = true := by
  decide +kernel

private theorem row08_mul000_parent_slice_0727 :
    ((row08_mul000Parents.drop 727).take 250).all (oneParentPrimeSeedParentCheck 428717762) = true := by
  decide +kernel

private theorem row08_mul000_parent_slice_0977 :
    ((row08_mul000Parents.drop 977).take 250).all (oneParentPrimeSeedParentCheck 428717762) = true := by
  decide +kernel

private theorem row08_mul000_parent_slice_1227 :
    ((row08_mul000Parents.drop 1227).take 250).all (oneParentPrimeSeedParentCheck 428717762) = true := by
  decide +kernel

private theorem row08_mul000_parent_slice_1477 :
    ((row08_mul000Parents.drop 1477).take 250).all (oneParentPrimeSeedParentCheck 428717762) = true := by
  decide +kernel

private theorem row08_mul000_parent_slice_1727 :
    ((row08_mul000Parents.drop 1727).take 250).all (oneParentPrimeSeedParentCheck 428717762) = true := by
  decide +kernel

private theorem row08_mul000_parent_slice_1977 :
    ((row08_mul000Parents.drop 1977).take 250).all (oneParentPrimeSeedParentCheck 428717762) = true := by
  decide +kernel

private theorem row08_mul000_parent_slice_2227 :
    ((row08_mul000Parents.drop 2227).take 250).all (oneParentPrimeSeedParentCheck 428717762) = true := by
  decide +kernel

private theorem row08_mul000_parent_slice_2477 :
    ((row08_mul000Parents.drop 2477).take 250).all (oneParentPrimeSeedParentCheck 428717762) = true := by
  decide +kernel

private theorem row08_mul000_parent_slice_2727 :
    ((row08_mul000Parents.drop 2727).take 250).all (oneParentPrimeSeedParentCheck 428717762) = true := by
  decide +kernel

private theorem row08_mul000_parent_slice_2977 :
    ((row08_mul000Parents.drop 2977).take 250).all (oneParentPrimeSeedParentCheck 428717762) = true := by
  decide +kernel

private theorem row08_mul000_parent_slice_3227 :
    ((row08_mul000Parents.drop 3227).take 250).all (oneParentPrimeSeedParentCheck 428717762) = true := by
  decide +kernel

private theorem row08_mul000_parent_slice_3477 :
    ((row08_mul000Parents.drop 3477).take 250).all (oneParentPrimeSeedParentCheck 428717762) = true := by
  decide +kernel

private theorem row08_mul000_parent_slice_3727 :
    ((row08_mul000Parents.drop 3727).take 250).all (oneParentPrimeSeedParentCheck 428717762) = true := by
  decide +kernel

private theorem row08_mul000_parent_slice_3977 :
    ((row08_mul000Parents.drop 3977).take 250).all (oneParentPrimeSeedParentCheck 428717762) = true := by
  decide +kernel

private theorem row08_mul000_parent_slice_4227 :
    ((row08_mul000Parents.drop 4227).take 250).all (oneParentPrimeSeedParentCheck 428717762) = true := by
  decide +kernel

private theorem row08_mul000_parent_slice_4477 :
    ((row08_mul000Parents.drop 4477).take 250).all (oneParentPrimeSeedParentCheck 428717762) = true := by
  decide +kernel

private theorem row08_mul000_parent_slice_4727 :
    ((row08_mul000Parents.drop 4727).take 250).all (oneParentPrimeSeedParentCheck 428717762) = true := by
  decide +kernel

private theorem row08_mul000_parent_slice_4977 :
    ((row08_mul000Parents.drop 4977).take 250).all (oneParentPrimeSeedParentCheck 428717762) = true := by
  decide +kernel

private theorem row08_mul000_parent_slice_5227 :
    (row08_mul000Parents.drop 5227).all (oneParentPrimeSeedParentCheck 428717762) = true := by
  decide +kernel

private theorem row08_mul000_checked : oneParentPrimeSeedMultiplierCheck 428717762 = true := by
  apply one_parent_prime_seed_multiplier_check_of_parents
  have h4977 : (row08_mul000Parents.drop 4977).all (oneParentPrimeSeedParentCheck 428717762) = true :=
    all_of_take_and_drop row08_mul000_parent_slice_4977 (by
      simpa only [List.drop_drop] using row08_mul000_parent_slice_5227)
  have h4727 : (row08_mul000Parents.drop 4727).all (oneParentPrimeSeedParentCheck 428717762) = true :=
    all_of_take_and_drop row08_mul000_parent_slice_4727 (by
      simpa only [List.drop_drop] using h4977)
  have h4477 : (row08_mul000Parents.drop 4477).all (oneParentPrimeSeedParentCheck 428717762) = true :=
    all_of_take_and_drop row08_mul000_parent_slice_4477 (by
      simpa only [List.drop_drop] using h4727)
  have h4227 : (row08_mul000Parents.drop 4227).all (oneParentPrimeSeedParentCheck 428717762) = true :=
    all_of_take_and_drop row08_mul000_parent_slice_4227 (by
      simpa only [List.drop_drop] using h4477)
  have h3977 : (row08_mul000Parents.drop 3977).all (oneParentPrimeSeedParentCheck 428717762) = true :=
    all_of_take_and_drop row08_mul000_parent_slice_3977 (by
      simpa only [List.drop_drop] using h4227)
  have h3727 : (row08_mul000Parents.drop 3727).all (oneParentPrimeSeedParentCheck 428717762) = true :=
    all_of_take_and_drop row08_mul000_parent_slice_3727 (by
      simpa only [List.drop_drop] using h3977)
  have h3477 : (row08_mul000Parents.drop 3477).all (oneParentPrimeSeedParentCheck 428717762) = true :=
    all_of_take_and_drop row08_mul000_parent_slice_3477 (by
      simpa only [List.drop_drop] using h3727)
  have h3227 : (row08_mul000Parents.drop 3227).all (oneParentPrimeSeedParentCheck 428717762) = true :=
    all_of_take_and_drop row08_mul000_parent_slice_3227 (by
      simpa only [List.drop_drop] using h3477)
  have h2977 : (row08_mul000Parents.drop 2977).all (oneParentPrimeSeedParentCheck 428717762) = true :=
    all_of_take_and_drop row08_mul000_parent_slice_2977 (by
      simpa only [List.drop_drop] using h3227)
  have h2727 : (row08_mul000Parents.drop 2727).all (oneParentPrimeSeedParentCheck 428717762) = true :=
    all_of_take_and_drop row08_mul000_parent_slice_2727 (by
      simpa only [List.drop_drop] using h2977)
  have h2477 : (row08_mul000Parents.drop 2477).all (oneParentPrimeSeedParentCheck 428717762) = true :=
    all_of_take_and_drop row08_mul000_parent_slice_2477 (by
      simpa only [List.drop_drop] using h2727)
  have h2227 : (row08_mul000Parents.drop 2227).all (oneParentPrimeSeedParentCheck 428717762) = true :=
    all_of_take_and_drop row08_mul000_parent_slice_2227 (by
      simpa only [List.drop_drop] using h2477)
  have h1977 : (row08_mul000Parents.drop 1977).all (oneParentPrimeSeedParentCheck 428717762) = true :=
    all_of_take_and_drop row08_mul000_parent_slice_1977 (by
      simpa only [List.drop_drop] using h2227)
  have h1727 : (row08_mul000Parents.drop 1727).all (oneParentPrimeSeedParentCheck 428717762) = true :=
    all_of_take_and_drop row08_mul000_parent_slice_1727 (by
      simpa only [List.drop_drop] using h1977)
  have h1477 : (row08_mul000Parents.drop 1477).all (oneParentPrimeSeedParentCheck 428717762) = true :=
    all_of_take_and_drop row08_mul000_parent_slice_1477 (by
      simpa only [List.drop_drop] using h1727)
  have h1227 : (row08_mul000Parents.drop 1227).all (oneParentPrimeSeedParentCheck 428717762) = true :=
    all_of_take_and_drop row08_mul000_parent_slice_1227 (by
      simpa only [List.drop_drop] using h1477)
  have h0977 : (row08_mul000Parents.drop 977).all (oneParentPrimeSeedParentCheck 428717762) = true :=
    all_of_take_and_drop row08_mul000_parent_slice_0977 (by
      simpa only [List.drop_drop] using h1227)
  have h0727 : (row08_mul000Parents.drop 727).all (oneParentPrimeSeedParentCheck 428717762) = true :=
    all_of_take_and_drop row08_mul000_parent_slice_0727 (by
      simpa only [List.drop_drop] using h0977)
  have h0500 : (row08_mul000Parents.drop 500).all (oneParentPrimeSeedParentCheck 428717762) = true :=
    all_of_take_and_drop row08_mul000_parent_slice_0500 (by
      simpa only [List.drop_drop] using h0727)
  have h0250 : (row08_mul000Parents.drop 250).all (oneParentPrimeSeedParentCheck 428717762) = true :=
    all_of_take_and_drop row08_mul000_parent_slice_0250 (by
      simpa only [List.drop_drop] using h0500)
  have h0000 : (row08_mul000Parents.drop 0).all (oneParentPrimeSeedParentCheck 428717762) = true :=
    all_of_take_and_drop row08_mul000_parent_slice_0000 (by
      simpa only [List.drop_drop] using h0250)
  simpa only [List.drop_zero, row08_mul000Parents] using h0000

private theorem row08_multiplier_slice_0000 :
    (((oneParentCompositeElevenMultipliers 8).drop 0).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  have hMultiplier : (((oneParentCompositeElevenMultipliers 8).drop 0).take 1) = [428717762] := by
    decide +kernel
  simp only [hMultiplier, List.all_cons, List.all_nil, row08_mul000_checked, Bool.and_self]

private theorem row08_multiplier_slice_0001 :
    (((oneParentCompositeElevenMultipliers 8).drop 1).take 4).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

private theorem row08_multiplier_slice_0005 :
    (((oneParentCompositeElevenMultipliers 8).drop 5).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

private theorem row08_multiplier_slice_0006 :
    (((oneParentCompositeElevenMultipliers 8).drop 6).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

private theorem row08_multiplier_slice_0007 :
    (((oneParentCompositeElevenMultipliers 8).drop 7).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

private def row08_mul008Parents : List ℕ := oneParentPrimeSeedParents 11763130844645755454

private theorem row08_mul008_parent_slice_0000 :
    ((row08_mul008Parents.drop 0).take 250).all (oneParentPrimeSeedParentCheck 11763130844645755454) = true := by
  decide +kernel

private theorem row08_mul008_parent_slice_0250 :
    (row08_mul008Parents.drop 250).all (oneParentPrimeSeedParentCheck 11763130844645755454) = true := by
  decide +kernel

private theorem row08_mul008_checked : oneParentPrimeSeedMultiplierCheck 11763130844645755454 = true := by
  apply one_parent_prime_seed_multiplier_check_of_parents
  have h0000 : (row08_mul008Parents.drop 0).all (oneParentPrimeSeedParentCheck 11763130844645755454) = true :=
    all_of_take_and_drop row08_mul008_parent_slice_0000 (by
      simpa only [List.drop_drop] using row08_mul008_parent_slice_0250)
  simpa only [List.drop_zero, row08_mul008Parents] using h0000

private theorem row08_multiplier_slice_0008 :
    (((oneParentCompositeElevenMultipliers 8).drop 8).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  have hMultiplier : (((oneParentCompositeElevenMultipliers 8).drop 8).take 1) = [11763130844645755454] := by
    decide +kernel
  simp only [hMultiplier, List.all_cons, List.all_nil, row08_mul008_checked, Bool.and_self]

private def row08_mul009Parents : List ℕ := oneParentPrimeSeedParents 1470391336342009862

private theorem row08_mul009_parent_slice_0000 :
    ((row08_mul009Parents.drop 0).take 250).all (oneParentPrimeSeedParentCheck 1470391336342009862) = true := by
  decide +kernel

private theorem row08_mul009_parent_slice_0250 :
    (row08_mul009Parents.drop 250).all (oneParentPrimeSeedParentCheck 1470391336342009862) = true := by
  decide +kernel

private theorem row08_mul009_checked : oneParentPrimeSeedMultiplierCheck 1470391336342009862 = true := by
  apply one_parent_prime_seed_multiplier_check_of_parents
  have h0000 : (row08_mul009Parents.drop 0).all (oneParentPrimeSeedParentCheck 1470391336342009862) = true :=
    all_of_take_and_drop row08_mul009_parent_slice_0000 (by
      simpa only [List.drop_drop] using row08_mul009_parent_slice_0250)
  simpa only [List.drop_zero, row08_mul009Parents] using h0000

private theorem row08_multiplier_slice_0009 :
    (((oneParentCompositeElevenMultipliers 8).drop 9).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  have hMultiplier : (((oneParentCompositeElevenMultipliers 8).drop 9).take 1) = [1470391336342009862] := by
    decide +kernel
  simp only [hMultiplier, List.all_cons, List.all_nil, row08_mul009_checked, Bool.and_self]

private def row08_mul010Parents : List ℕ := oneParentPrimeSeedParents 1122402001795973294

private theorem row08_mul010_parent_slice_0000 :
    ((row08_mul010Parents.drop 0).take 204).all (oneParentPrimeSeedParentCheck 1122402001795973294) = true := by
  decide +kernel

private theorem row08_mul010_parent_slice_0204 :
    (row08_mul010Parents.drop 204).all (oneParentPrimeSeedParentCheck 1122402001795973294) = true := by
  decide +kernel

private theorem row08_mul010_checked : oneParentPrimeSeedMultiplierCheck 1122402001795973294 = true := by
  apply one_parent_prime_seed_multiplier_check_of_parents
  have h0000 : (row08_mul010Parents.drop 0).all (oneParentPrimeSeedParentCheck 1122402001795973294) = true :=
    all_of_take_and_drop row08_mul010_parent_slice_0000 (by
      simpa only [List.drop_drop] using row08_mul010_parent_slice_0204)
  simpa only [List.drop_zero, row08_mul010Parents] using h0000

private theorem row08_multiplier_slice_0010 :
    (((oneParentCompositeElevenMultipliers 8).drop 10).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  have hMultiplier : (((oneParentCompositeElevenMultipliers 8).drop 10).take 1) = [1122402001795973294] := by
    decide +kernel
  simp only [hMultiplier, List.all_cons, List.all_nil, row08_mul010_checked, Bool.and_self]

private def row08_mul011Parents : List ℕ := oneParentPrimeSeedParents 920661749031508286

private theorem row08_mul011_parent_slice_0000 :
    ((row08_mul011Parents.drop 0).take 250).all (oneParentPrimeSeedParentCheck 920661749031508286) = true := by
  decide +kernel

private theorem row08_mul011_parent_slice_0250 :
    (row08_mul011Parents.drop 250).all (oneParentPrimeSeedParentCheck 920661749031508286) = true := by
  decide +kernel

private theorem row08_mul011_checked : oneParentPrimeSeedMultiplierCheck 920661749031508286 = true := by
  apply one_parent_prime_seed_multiplier_check_of_parents
  have h0000 : (row08_mul011Parents.drop 0).all (oneParentPrimeSeedParentCheck 920661749031508286) = true :=
    all_of_take_and_drop row08_mul011_parent_slice_0000 (by
      simpa only [List.drop_drop] using row08_mul011_parent_slice_0250)
  simpa only [List.drop_zero, row08_mul011Parents] using h0000

private theorem row08_multiplier_slice_0011 :
    (((oneParentCompositeElevenMultipliers 8).drop 11).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  have hMultiplier : (((oneParentCompositeElevenMultipliers 8).drop 11).take 1) = [920661749031508286] := by
    decide +kernel
  simp only [hMultiplier, List.all_cons, List.all_nil, row08_mul011_checked, Bool.and_self]

private def row08_mul012Parents : List ℕ := oneParentPrimeSeedParents 388863790575922442

private theorem row08_mul012_parent_slice_0000 :
    ((row08_mul012Parents.drop 0).take 250).all (oneParentPrimeSeedParentCheck 388863790575922442) = true := by
  decide +kernel

private theorem row08_mul012_parent_slice_0250 :
    (row08_mul012Parents.drop 250).all (oneParentPrimeSeedParentCheck 388863790575922442) = true := by
  decide +kernel

private theorem row08_mul012_checked : oneParentPrimeSeedMultiplierCheck 388863790575922442 = true := by
  apply one_parent_prime_seed_multiplier_check_of_parents
  have h0000 : (row08_mul012Parents.drop 0).all (oneParentPrimeSeedParentCheck 388863790575922442) = true :=
    all_of_take_and_drop row08_mul012_parent_slice_0000 (by
      simpa only [List.drop_drop] using row08_mul012_parent_slice_0250)
  simpa only [List.drop_zero, row08_mul012Parents] using h0000

private theorem row08_multiplier_slice_0012 :
    (((oneParentCompositeElevenMultipliers 8).drop 12).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  have hMultiplier : (((oneParentCompositeElevenMultipliers 8).drop 12).take 1) = [388863790575922442] := by
    decide +kernel
  simp only [hMultiplier, List.all_cons, List.all_nil, row08_mul012_checked, Bool.and_self]

private def row08_mul013Parents : List ℕ := oneParentPrimeSeedParents 920664383073438014

private theorem row08_mul013_parent_slice_0000 :
    ((row08_mul013Parents.drop 0).take 224).all (oneParentPrimeSeedParentCheck 920664383073438014) = true := by
  decide +kernel

private theorem row08_mul013_parent_slice_0224 :
    (row08_mul013Parents.drop 224).all (oneParentPrimeSeedParentCheck 920664383073438014) = true := by
  decide +kernel

private theorem row08_mul013_checked : oneParentPrimeSeedMultiplierCheck 920664383073438014 = true := by
  apply one_parent_prime_seed_multiplier_check_of_parents
  have h0000 : (row08_mul013Parents.drop 0).all (oneParentPrimeSeedParentCheck 920664383073438014) = true :=
    all_of_take_and_drop row08_mul013_parent_slice_0000 (by
      simpa only [List.drop_drop] using row08_mul013_parent_slice_0224)
  simpa only [List.drop_zero, row08_mul013Parents] using h0000

private theorem row08_multiplier_slice_0013 :
    (((oneParentCompositeElevenMultipliers 8).drop 13).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  have hMultiplier : (((oneParentCompositeElevenMultipliers 8).drop 13).take 1) = [920664383073438014] := by
    decide +kernel
  simp only [hMultiplier, List.all_cons, List.all_nil, row08_mul013_checked, Bool.and_self]

private theorem row08_multiplier_slice_0014 :
    (((oneParentCompositeElevenMultipliers 8).drop 14).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

private def row08_mul015Parents : List ℕ := oneParentPrimeSeedParents 6962524399806335294

private theorem row08_mul015_parent_slice_0000 :
    ((row08_mul015Parents.drop 0).take 230).all (oneParentPrimeSeedParentCheck 6962524399806335294) = true := by
  decide +kernel

private theorem row08_mul015_parent_slice_0230 :
    (row08_mul015Parents.drop 230).all (oneParentPrimeSeedParentCheck 6962524399806335294) = true := by
  decide +kernel

private theorem row08_mul015_checked : oneParentPrimeSeedMultiplierCheck 6962524399806335294 = true := by
  apply one_parent_prime_seed_multiplier_check_of_parents
  have h0000 : (row08_mul015Parents.drop 0).all (oneParentPrimeSeedParentCheck 6962524399806335294) = true :=
    all_of_take_and_drop row08_mul015_parent_slice_0000 (by
      simpa only [List.drop_drop] using row08_mul015_parent_slice_0230)
  simpa only [List.drop_zero, row08_mul015Parents] using h0000

private theorem row08_multiplier_slice_0015 :
    (((oneParentCompositeElevenMultipliers 8).drop 15).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  have hMultiplier : (((oneParentCompositeElevenMultipliers 8).drop 15).take 1) = [6962524399806335294] := by
    decide +kernel
  simp only [hMultiplier, List.all_cons, List.all_nil, row08_mul015_checked, Bool.and_self]

private theorem row08_multiplier_slice_0016 :
    ((oneParentCompositeElevenMultipliers 8).drop 16).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

theorem one_parent_prime_seed_row_08 : oneParentPrimeSeedRow 8 = true := by
  have h0015 : ((oneParentCompositeElevenMultipliers 8).drop 15).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row08_multiplier_slice_0015 (by
      simpa only [List.drop_drop] using row08_multiplier_slice_0016)
  have h0014 : ((oneParentCompositeElevenMultipliers 8).drop 14).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row08_multiplier_slice_0014 (by
      simpa only [List.drop_drop] using h0015)
  have h0013 : ((oneParentCompositeElevenMultipliers 8).drop 13).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row08_multiplier_slice_0013 (by
      simpa only [List.drop_drop] using h0014)
  have h0012 : ((oneParentCompositeElevenMultipliers 8).drop 12).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row08_multiplier_slice_0012 (by
      simpa only [List.drop_drop] using h0013)
  have h0011 : ((oneParentCompositeElevenMultipliers 8).drop 11).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row08_multiplier_slice_0011 (by
      simpa only [List.drop_drop] using h0012)
  have h0010 : ((oneParentCompositeElevenMultipliers 8).drop 10).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row08_multiplier_slice_0010 (by
      simpa only [List.drop_drop] using h0011)
  have h0009 : ((oneParentCompositeElevenMultipliers 8).drop 9).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row08_multiplier_slice_0009 (by
      simpa only [List.drop_drop] using h0010)
  have h0008 : ((oneParentCompositeElevenMultipliers 8).drop 8).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row08_multiplier_slice_0008 (by
      simpa only [List.drop_drop] using h0009)
  have h0007 : ((oneParentCompositeElevenMultipliers 8).drop 7).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row08_multiplier_slice_0007 (by
      simpa only [List.drop_drop] using h0008)
  have h0006 : ((oneParentCompositeElevenMultipliers 8).drop 6).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row08_multiplier_slice_0006 (by
      simpa only [List.drop_drop] using h0007)
  have h0005 : ((oneParentCompositeElevenMultipliers 8).drop 5).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row08_multiplier_slice_0005 (by
      simpa only [List.drop_drop] using h0006)
  have h0001 : ((oneParentCompositeElevenMultipliers 8).drop 1).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row08_multiplier_slice_0001 (by
      simpa only [List.drop_drop] using h0005)
  have h0000 : ((oneParentCompositeElevenMultipliers 8).drop 0).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row08_multiplier_slice_0000 (by
      simpa only [List.drop_drop] using h0001)
  simpa only [List.drop_zero, oneParentPrimeSeedRow] using h0000

end OMA.Erdos1052Z11NearOneParentPrimeSeedRows
