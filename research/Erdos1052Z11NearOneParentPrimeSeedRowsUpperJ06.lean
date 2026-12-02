import Erdos1052Z11NearOneParentPrimeSeedRowsUpperJ06First
import Erdos1052Z11NearOneParentPrimeSeedRowsUpperSlices
import Erdos1052Z11NearCoreOnlyPrimeSeedsData

namespace OMA.Erdos1052Z11NearOneParentPrimeSeedRows

open OMA.Erdos1052Z11NearCoreOnlyPrimeSeedsData (all_of_take_and_drop)
open OMA.Erdos1052Z11NearOneParentCompositeElevenRowsData (oneParentCompositeElevenMultipliers)
open OMA.Erdos1052Z11NearOneParentPrimeSeedRowsData

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private theorem row06_multiplier_slice_0000 :
    (((oneParentCompositeElevenMultipliers 6).drop 0).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  have hMultiplier : (((oneParentCompositeElevenMultipliers 6).drop 0).take 1) = [3543122] := by
    decide +kernel
  simp only [hMultiplier, List.all_cons, List.all_nil, row06_mul000_checked, Bool.and_self]

private theorem row06_multiplier_slice_0001 :
    (((oneParentCompositeElevenMultipliers 6).drop 1).take 5).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

private theorem row06_multiplier_slice_0006 :
    (((oneParentCompositeElevenMultipliers 6).drop 6).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

private def row06_mul007Parents : List ℕ := oneParentPrimeSeedParents 7365315058036271534

private theorem row06_mul007_parent_slice_0000 :
    ((row06_mul007Parents.drop 0).take 206).all (oneParentPrimeSeedParentCheck 7365315058036271534) = true := by
  decide +kernel

private theorem row06_mul007_parent_slice_0206 :
    (row06_mul007Parents.drop 206).all (oneParentPrimeSeedParentCheck 7365315058036271534) = true := by
  decide +kernel

private theorem row06_mul007_checked : oneParentPrimeSeedMultiplierCheck 7365315058036271534 = true := by
  apply one_parent_prime_seed_multiplier_check_of_parents
  have h0000 : (row06_mul007Parents.drop 0).all (oneParentPrimeSeedParentCheck 7365315058036271534) = true :=
    all_of_take_and_drop row06_mul007_parent_slice_0000 (by
      simpa only [List.drop_drop] using row06_mul007_parent_slice_0206)
  simpa only [List.drop_zero, row06_mul007Parents] using h0000

private theorem row06_multiplier_slice_0007 :
    (((oneParentCompositeElevenMultipliers 6).drop 7).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  have hMultiplier : (((oneParentCompositeElevenMultipliers 6).drop 7).take 1) = [7365315058036271534] := by
    decide +kernel
  simp only [hMultiplier, List.all_cons, List.all_nil, row06_mul007_checked, Bool.and_self]

private def row06_mul008Parents : List ℕ := oneParentPrimeSeedParents 6962524400231509934

private theorem row06_mul008_parent_slice_0000 :
    ((row06_mul008Parents.drop 0).take 156).all (oneParentPrimeSeedParentCheck 6962524400231509934) = true := by
  decide +kernel

private theorem row06_mul008_parent_slice_0156 :
    (row06_mul008Parents.drop 156).all (oneParentPrimeSeedParentCheck 6962524400231509934) = true := by
  decide +kernel

private theorem row06_mul008_checked : oneParentPrimeSeedMultiplierCheck 6962524400231509934 = true := by
  apply one_parent_prime_seed_multiplier_check_of_parents
  have h0000 : (row06_mul008Parents.drop 0).all (oneParentPrimeSeedParentCheck 6962524400231509934) = true :=
    all_of_take_and_drop row06_mul008_parent_slice_0000 (by
      simpa only [List.drop_drop] using row06_mul008_parent_slice_0156)
  simpa only [List.drop_zero, row06_mul008Parents] using h0000

private theorem row06_multiplier_slice_0008 :
    (((oneParentCompositeElevenMultipliers 6).drop 8).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  have hMultiplier : (((oneParentCompositeElevenMultipliers 6).drop 8).take 1) = [6962524400231509934] := by
    decide +kernel
  simp only [hMultiplier, List.all_cons, List.all_nil, row06_mul008_checked, Bool.and_self]

private def row06_mul009Parents : List ℕ := oneParentPrimeSeedParents 584723504404455086

private theorem row06_mul009_parent_slice_0000 :
    ((row06_mul009Parents.drop 0).take 244).all (oneParentPrimeSeedParentCheck 584723504404455086) = true := by
  decide +kernel

private theorem row06_mul009_parent_slice_0244 :
    (row06_mul009Parents.drop 244).all (oneParentPrimeSeedParentCheck 584723504404455086) = true := by
  decide +kernel

private theorem row06_mul009_checked : oneParentPrimeSeedMultiplierCheck 584723504404455086 = true := by
  apply one_parent_prime_seed_multiplier_check_of_parents
  have h0000 : (row06_mul009Parents.drop 0).all (oneParentPrimeSeedParentCheck 584723504404455086) = true :=
    all_of_take_and_drop row06_mul009_parent_slice_0000 (by
      simpa only [List.drop_drop] using row06_mul009_parent_slice_0244)
  simpa only [List.drop_zero, row06_mul009Parents] using h0000

private theorem row06_multiplier_slice_0009 :
    (((oneParentCompositeElevenMultipliers 6).drop 9).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  have hMultiplier : (((oneParentCompositeElevenMultipliers 6).drop 9).take 1) = [584723504404455086] := by
    decide +kernel
  simp only [hMultiplier, List.all_cons, List.all_nil, row06_mul009_checked, Bool.and_self]

private def row06_mul010Parents : List ℕ := oneParentPrimeSeedParents 97215957393766574

private theorem row06_mul010_parent_slice_0000 :
    ((row06_mul010Parents.drop 0).take 181).all (oneParentPrimeSeedParentCheck 97215957393766574) = true := by
  decide +kernel

private theorem row06_mul010_parent_slice_0181 :
    ((row06_mul010Parents.drop 181).take 161).all (oneParentPrimeSeedParentCheck 97215957393766574) = true := by
  decide +kernel

private theorem row06_mul010_parent_slice_0342 :
    ((row06_mul010Parents.drop 342).take 155).all (oneParentPrimeSeedParentCheck 97215957393766574) = true := by
  decide +kernel

private theorem row06_mul010_parent_slice_0497 :
    (row06_mul010Parents.drop 497).all (oneParentPrimeSeedParentCheck 97215957393766574) = true := by
  decide +kernel

private theorem row06_mul010_checked : oneParentPrimeSeedMultiplierCheck 97215957393766574 = true := by
  apply one_parent_prime_seed_multiplier_check_of_parents
  have h0342 : (row06_mul010Parents.drop 342).all (oneParentPrimeSeedParentCheck 97215957393766574) = true :=
    all_of_take_and_drop row06_mul010_parent_slice_0342 (by
      simpa only [List.drop_drop] using row06_mul010_parent_slice_0497)
  have h0181 : (row06_mul010Parents.drop 181).all (oneParentPrimeSeedParentCheck 97215957393766574) = true :=
    all_of_take_and_drop row06_mul010_parent_slice_0181 (by
      simpa only [List.drop_drop] using h0342)
  have h0000 : (row06_mul010Parents.drop 0).all (oneParentPrimeSeedParentCheck 97215957393766574) = true :=
    all_of_take_and_drop row06_mul010_parent_slice_0000 (by
      simpa only [List.drop_drop] using h0181)
  simpa only [List.drop_zero, row06_mul010Parents] using h0000

private theorem row06_multiplier_slice_0010 :
    (((oneParentCompositeElevenMultipliers 6).drop 10).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  have hMultiplier : (((oneParentCompositeElevenMultipliers 6).drop 10).take 1) = [97215957393766574] := by
    decide +kernel
  simp only [hMultiplier, List.all_cons, List.all_nil, row06_mul010_checked, Bool.and_self]

private def row06_mul011Parents : List ℕ := oneParentPrimeSeedParents 12151994515223222

private theorem row06_mul011_parent_slice_0000 :
    ((row06_mul011Parents.drop 0).take 250).all (oneParentPrimeSeedParentCheck 12151994515223222) = true := by
  decide +kernel

private theorem row06_mul011_parent_slice_0250 :
    ((row06_mul011Parents.drop 250).take 250).all (oneParentPrimeSeedParentCheck 12151994515223222) = true := by
  decide +kernel

private theorem row06_mul011_parent_slice_0500 :
    (row06_mul011Parents.drop 500).all (oneParentPrimeSeedParentCheck 12151994515223222) = true := by
  decide +kernel

private theorem row06_mul011_checked : oneParentPrimeSeedMultiplierCheck 12151994515223222 = true := by
  apply one_parent_prime_seed_multiplier_check_of_parents
  have h0250 : (row06_mul011Parents.drop 250).all (oneParentPrimeSeedParentCheck 12151994515223222) = true :=
    all_of_take_and_drop row06_mul011_parent_slice_0250 (by
      simpa only [List.drop_drop] using row06_mul011_parent_slice_0500)
  have h0000 : (row06_mul011Parents.drop 0).all (oneParentPrimeSeedParentCheck 12151994515223222) = true :=
    all_of_take_and_drop row06_mul011_parent_slice_0000 (by
      simpa only [List.drop_drop] using h0250)
  simpa only [List.drop_zero, row06_mul011Parents] using h0000

private theorem row06_multiplier_slice_0011 :
    (((oneParentCompositeElevenMultipliers 6).drop 11).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  have hMultiplier : (((oneParentCompositeElevenMultipliers 6).drop 11).take 1) = [12151994515223222] := by
    decide +kernel
  simp only [hMultiplier, List.all_cons, List.all_nil, row06_mul011_checked, Bool.and_self]

private def row06_mul012Parents : List ℕ := oneParentPrimeSeedParents 9276049601619614

private theorem row06_mul012_parent_slice_0000 :
    ((row06_mul012Parents.drop 0).take 186).all (oneParentPrimeSeedParentCheck 9276049601619614) = true := by
  decide +kernel

private theorem row06_mul012_parent_slice_0186 :
    ((row06_mul012Parents.drop 186).take 244).all (oneParentPrimeSeedParentCheck 9276049601619614) = true := by
  decide +kernel

private theorem row06_mul012_parent_slice_0430 :
    ((row06_mul012Parents.drop 430).take 187).all (oneParentPrimeSeedParentCheck 9276049601619614) = true := by
  decide +kernel

private theorem row06_mul012_parent_slice_0617 :
    (row06_mul012Parents.drop 617).all (oneParentPrimeSeedParentCheck 9276049601619614) = true := by
  decide +kernel

private theorem row06_mul012_checked : oneParentPrimeSeedMultiplierCheck 9276049601619614 = true := by
  apply one_parent_prime_seed_multiplier_check_of_parents
  have h0430 : (row06_mul012Parents.drop 430).all (oneParentPrimeSeedParentCheck 9276049601619614) = true :=
    all_of_take_and_drop row06_mul012_parent_slice_0430 (by
      simpa only [List.drop_drop] using row06_mul012_parent_slice_0617)
  have h0186 : (row06_mul012Parents.drop 186).all (oneParentPrimeSeedParentCheck 9276049601619614) = true :=
    all_of_take_and_drop row06_mul012_parent_slice_0186 (by
      simpa only [List.drop_drop] using h0430)
  have h0000 : (row06_mul012Parents.drop 0).all (oneParentPrimeSeedParentCheck 9276049601619614) = true :=
    all_of_take_and_drop row06_mul012_parent_slice_0000 (by
      simpa only [List.drop_drop] using h0186)
  simpa only [List.drop_zero, row06_mul012Parents] using h0000

private theorem row06_multiplier_slice_0012 :
    (((oneParentCompositeElevenMultipliers 6).drop 12).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  have hMultiplier : (((oneParentCompositeElevenMultipliers 6).drop 12).take 1) = [9276049601619614] := by
    decide +kernel
  simp only [hMultiplier, List.all_cons, List.all_nil, row06_mul012_checked, Bool.and_self]

private def row06_mul013Parents : List ℕ := oneParentPrimeSeedParents 7608774785384366

private theorem row06_mul013_parent_slice_0000 :
    ((row06_mul013Parents.drop 0).take 250).all (oneParentPrimeSeedParentCheck 7608774785384366) = true := by
  decide +kernel

private theorem row06_mul013_parent_slice_0250 :
    ((row06_mul013Parents.drop 250).take 250).all (oneParentPrimeSeedParentCheck 7608774785384366) = true := by
  decide +kernel

private theorem row06_mul013_parent_slice_0500 :
    (row06_mul013Parents.drop 500).all (oneParentPrimeSeedParentCheck 7608774785384366) = true := by
  decide +kernel

private theorem row06_mul013_checked : oneParentPrimeSeedMultiplierCheck 7608774785384366 = true := by
  apply one_parent_prime_seed_multiplier_check_of_parents
  have h0250 : (row06_mul013Parents.drop 250).all (oneParentPrimeSeedParentCheck 7608774785384366) = true :=
    all_of_take_and_drop row06_mul013_parent_slice_0250 (by
      simpa only [List.drop_drop] using row06_mul013_parent_slice_0500)
  have h0000 : (row06_mul013Parents.drop 0).all (oneParentPrimeSeedParentCheck 7608774785384366) = true :=
    all_of_take_and_drop row06_mul013_parent_slice_0000 (by
      simpa only [List.drop_drop] using h0250)
  simpa only [List.drop_zero, row06_mul013Parents] using h0000

private theorem row06_multiplier_slice_0013 :
    (((oneParentCompositeElevenMultipliers 6).drop 13).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  have hMultiplier : (((oneParentCompositeElevenMultipliers 6).drop 13).take 1) = [7608774785384366] := by
    decide +kernel
  simp only [hMultiplier, List.all_cons, List.all_nil, row06_mul013_checked, Bool.and_self]

private def row06_mul014Parents : List ℕ := oneParentPrimeSeedParents 3213750335338202

private theorem row06_mul014_parent_slice_0000 :
    ((row06_mul014Parents.drop 0).take 250).all (oneParentPrimeSeedParentCheck 3213750335338202) = true := by
  decide +kernel

private theorem row06_mul014_parent_slice_0250 :
    ((row06_mul014Parents.drop 250).take 250).all (oneParentPrimeSeedParentCheck 3213750335338202) = true := by
  decide +kernel

private theorem row06_mul014_parent_slice_0500 :
    ((row06_mul014Parents.drop 500).take 250).all (oneParentPrimeSeedParentCheck 3213750335338202) = true := by
  decide +kernel

private theorem row06_mul014_parent_slice_0750 :
    (row06_mul014Parents.drop 750).all (oneParentPrimeSeedParentCheck 3213750335338202) = true := by
  decide +kernel

private theorem row06_mul014_checked : oneParentPrimeSeedMultiplierCheck 3213750335338202 = true := by
  apply one_parent_prime_seed_multiplier_check_of_parents
  have h0500 : (row06_mul014Parents.drop 500).all (oneParentPrimeSeedParentCheck 3213750335338202) = true :=
    all_of_take_and_drop row06_mul014_parent_slice_0500 (by
      simpa only [List.drop_drop] using row06_mul014_parent_slice_0750)
  have h0250 : (row06_mul014Parents.drop 250).all (oneParentPrimeSeedParentCheck 3213750335338202) = true :=
    all_of_take_and_drop row06_mul014_parent_slice_0250 (by
      simpa only [List.drop_drop] using h0500)
  have h0000 : (row06_mul014Parents.drop 0).all (oneParentPrimeSeedParentCheck 3213750335338202) = true :=
    all_of_take_and_drop row06_mul014_parent_slice_0000 (by
      simpa only [List.drop_drop] using h0250)
  simpa only [List.drop_zero, row06_mul014Parents] using h0000

private theorem row06_multiplier_slice_0014 :
    (((oneParentCompositeElevenMultipliers 6).drop 14).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  have hMultiplier : (((oneParentCompositeElevenMultipliers 6).drop 14).take 1) = [3213750335338202] := by
    decide +kernel
  simp only [hMultiplier, List.all_cons, List.all_nil, row06_mul014_checked, Bool.and_self]

private theorem row06_multiplier_slice_0015 :
    (((oneParentCompositeElevenMultipliers 6).drop 15).take 6).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

private def row06_mul021Parents : List ℕ := oneParentPrimeSeedParents 7608796554325934

private theorem row06_mul021_parent_slice_0000 :
    ((row06_mul021Parents.drop 0).take 240).all (oneParentPrimeSeedParentCheck 7608796554325934) = true := by
  decide +kernel

private theorem row06_mul021_parent_slice_0240 :
    ((row06_mul021Parents.drop 240).take 176).all (oneParentPrimeSeedParentCheck 7608796554325934) = true := by
  decide +kernel

private theorem row06_mul021_parent_slice_0416 :
    ((row06_mul021Parents.drop 416).take 225).all (oneParentPrimeSeedParentCheck 7608796554325934) = true := by
  decide +kernel

private theorem row06_mul021_parent_slice_0641 :
    (row06_mul021Parents.drop 641).all (oneParentPrimeSeedParentCheck 7608796554325934) = true := by
  decide +kernel

private theorem row06_mul021_checked : oneParentPrimeSeedMultiplierCheck 7608796554325934 = true := by
  apply one_parent_prime_seed_multiplier_check_of_parents
  have h0416 : (row06_mul021Parents.drop 416).all (oneParentPrimeSeedParentCheck 7608796554325934) = true :=
    all_of_take_and_drop row06_mul021_parent_slice_0416 (by
      simpa only [List.drop_drop] using row06_mul021_parent_slice_0641)
  have h0240 : (row06_mul021Parents.drop 240).all (oneParentPrimeSeedParentCheck 7608796554325934) = true :=
    all_of_take_and_drop row06_mul021_parent_slice_0240 (by
      simpa only [List.drop_drop] using h0416)
  have h0000 : (row06_mul021Parents.drop 0).all (oneParentPrimeSeedParentCheck 7608796554325934) = true :=
    all_of_take_and_drop row06_mul021_parent_slice_0000 (by
      simpa only [List.drop_drop] using h0240)
  simpa only [List.drop_zero, row06_mul021Parents] using h0000

private theorem row06_multiplier_slice_0021 :
    (((oneParentCompositeElevenMultipliers 6).drop 21).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  have hMultiplier : (((oneParentCompositeElevenMultipliers 6).drop 21).take 1) = [7608796554325934] := by
    decide +kernel
  simp only [hMultiplier, List.all_cons, List.all_nil, row06_mul021_checked, Bool.and_self]

private theorem row06_multiplier_slice_0022 :
    (((oneParentCompositeElevenMultipliers 6).drop 22).take 4).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

private def row06_mul026Parents : List ℕ := oneParentPrimeSeedParents 57541523965341614

private theorem row06_mul026_parent_slice_0000 :
    ((row06_mul026Parents.drop 0).take 201).all (oneParentPrimeSeedParentCheck 57541523965341614) = true := by
  decide +kernel

private theorem row06_mul026_parent_slice_0201 :
    ((row06_mul026Parents.drop 201).take 204).all (oneParentPrimeSeedParentCheck 57541523965341614) = true := by
  decide +kernel

private theorem row06_mul026_parent_slice_0405 :
    (row06_mul026Parents.drop 405).all (oneParentPrimeSeedParentCheck 57541523965341614) = true := by
  decide +kernel

private theorem row06_mul026_checked : oneParentPrimeSeedMultiplierCheck 57541523965341614 = true := by
  apply one_parent_prime_seed_multiplier_check_of_parents
  have h0201 : (row06_mul026Parents.drop 201).all (oneParentPrimeSeedParentCheck 57541523965341614) = true :=
    all_of_take_and_drop row06_mul026_parent_slice_0201 (by
      simpa only [List.drop_drop] using row06_mul026_parent_slice_0405)
  have h0000 : (row06_mul026Parents.drop 0).all (oneParentPrimeSeedParentCheck 57541523965341614) = true :=
    all_of_take_and_drop row06_mul026_parent_slice_0000 (by
      simpa only [List.drop_drop] using h0201)
  simpa only [List.drop_zero, row06_mul026Parents] using h0000

private theorem row06_multiplier_slice_0026 :
    (((oneParentCompositeElevenMultipliers 6).drop 26).take 1).all oneParentPrimeSeedMultiplierCheck = true := by
  have hMultiplier : (((oneParentCompositeElevenMultipliers 6).drop 26).take 1) = [57541523965341614] := by
    decide +kernel
  simp only [hMultiplier, List.all_cons, List.all_nil, row06_mul026_checked, Bool.and_self]

private theorem row06_multiplier_slice_0027 :
    ((oneParentCompositeElevenMultipliers 6).drop 27).all oneParentPrimeSeedMultiplierCheck = true := by
  decide +kernel

theorem one_parent_prime_seed_row_06 : oneParentPrimeSeedRow 6 = true := by
  have h0026 : ((oneParentCompositeElevenMultipliers 6).drop 26).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row06_multiplier_slice_0026 (by
      simpa only [List.drop_drop] using row06_multiplier_slice_0027)
  have h0022 : ((oneParentCompositeElevenMultipliers 6).drop 22).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row06_multiplier_slice_0022 (by
      simpa only [List.drop_drop] using h0026)
  have h0021 : ((oneParentCompositeElevenMultipliers 6).drop 21).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row06_multiplier_slice_0021 (by
      simpa only [List.drop_drop] using h0022)
  have h0015 : ((oneParentCompositeElevenMultipliers 6).drop 15).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row06_multiplier_slice_0015 (by
      simpa only [List.drop_drop] using h0021)
  have h0014 : ((oneParentCompositeElevenMultipliers 6).drop 14).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row06_multiplier_slice_0014 (by
      simpa only [List.drop_drop] using h0015)
  have h0013 : ((oneParentCompositeElevenMultipliers 6).drop 13).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row06_multiplier_slice_0013 (by
      simpa only [List.drop_drop] using h0014)
  have h0012 : ((oneParentCompositeElevenMultipliers 6).drop 12).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row06_multiplier_slice_0012 (by
      simpa only [List.drop_drop] using h0013)
  have h0011 : ((oneParentCompositeElevenMultipliers 6).drop 11).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row06_multiplier_slice_0011 (by
      simpa only [List.drop_drop] using h0012)
  have h0010 : ((oneParentCompositeElevenMultipliers 6).drop 10).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row06_multiplier_slice_0010 (by
      simpa only [List.drop_drop] using h0011)
  have h0009 : ((oneParentCompositeElevenMultipliers 6).drop 9).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row06_multiplier_slice_0009 (by
      simpa only [List.drop_drop] using h0010)
  have h0008 : ((oneParentCompositeElevenMultipliers 6).drop 8).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row06_multiplier_slice_0008 (by
      simpa only [List.drop_drop] using h0009)
  have h0007 : ((oneParentCompositeElevenMultipliers 6).drop 7).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row06_multiplier_slice_0007 (by
      simpa only [List.drop_drop] using h0008)
  have h0006 : ((oneParentCompositeElevenMultipliers 6).drop 6).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row06_multiplier_slice_0006 (by
      simpa only [List.drop_drop] using h0007)
  have h0001 : ((oneParentCompositeElevenMultipliers 6).drop 1).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row06_multiplier_slice_0001 (by
      simpa only [List.drop_drop] using h0006)
  have h0000 : ((oneParentCompositeElevenMultipliers 6).drop 0).all oneParentPrimeSeedMultiplierCheck = true :=
    all_of_take_and_drop row06_multiplier_slice_0000 (by
      simpa only [List.drop_drop] using h0001)
  simpa only [List.drop_zero, oneParentPrimeSeedRow] using h0000

end OMA.Erdos1052Z11NearOneParentPrimeSeedRows
