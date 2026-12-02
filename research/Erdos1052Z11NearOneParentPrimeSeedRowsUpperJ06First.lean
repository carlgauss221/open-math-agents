import Erdos1052Z11NearOneParentPrimeSeedRowsUpperSlices
import Erdos1052Z11NearCoreOnlyPrimeSeedsData

namespace OMA.Erdos1052Z11NearOneParentPrimeSeedRows

open OMA.Erdos1052Z11NearCoreOnlyPrimeSeedsData (all_of_take_and_drop)
open OMA.Erdos1052Z11NearOneParentCompositeElevenRowsData (oneParentCompositeElevenMultipliers)
open OMA.Erdos1052Z11NearOneParentPrimeSeedRowsData

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private def row06_mul000Parents : List ℕ := oneParentPrimeSeedParents 3543122

private theorem row06_mul000_parent_slice_0000 :
    ((row06_mul000Parents.drop 0).take 250).all (oneParentPrimeSeedParentCheck 3543122) = true := by
  decide +kernel

private theorem row06_mul000_parent_slice_0250 :
    ((row06_mul000Parents.drop 250).take 250).all (oneParentPrimeSeedParentCheck 3543122) = true := by
  decide +kernel

private theorem row06_mul000_parent_slice_0500 :
    ((row06_mul000Parents.drop 500).take 250).all (oneParentPrimeSeedParentCheck 3543122) = true := by
  decide +kernel

private theorem row06_mul000_parent_slice_0750 :
    ((row06_mul000Parents.drop 750).take 250).all (oneParentPrimeSeedParentCheck 3543122) = true := by
  decide +kernel

private theorem row06_mul000_parent_slice_1000 :
    ((row06_mul000Parents.drop 1000).take 250).all (oneParentPrimeSeedParentCheck 3543122) = true := by
  decide +kernel

private theorem row06_mul000_parent_slice_1250 :
    ((row06_mul000Parents.drop 1250).take 250).all (oneParentPrimeSeedParentCheck 3543122) = true := by
  decide +kernel

private theorem row06_mul000_parent_slice_1500 :
    ((row06_mul000Parents.drop 1500).take 250).all (oneParentPrimeSeedParentCheck 3543122) = true := by
  decide +kernel

private theorem row06_mul000_parent_slice_1750 :
    ((row06_mul000Parents.drop 1750).take 250).all (oneParentPrimeSeedParentCheck 3543122) = true := by
  decide +kernel

private theorem row06_mul000_parent_slice_2000 :
    ((row06_mul000Parents.drop 2000).take 249).all (oneParentPrimeSeedParentCheck 3543122) = true := by
  decide +kernel

private theorem row06_mul000_parent_slice_2249 :
    ((row06_mul000Parents.drop 2249).take 250).all (oneParentPrimeSeedParentCheck 3543122) = true := by
  decide +kernel

private theorem row06_mul000_parent_slice_2499 :
    ((row06_mul000Parents.drop 2499).take 250).all (oneParentPrimeSeedParentCheck 3543122) = true := by
  decide +kernel

private theorem row06_mul000_parent_slice_2749 :
    ((row06_mul000Parents.drop 2749).take 250).all (oneParentPrimeSeedParentCheck 3543122) = true := by
  decide +kernel

private theorem row06_mul000_parent_slice_2999 :
    ((row06_mul000Parents.drop 2999).take 250).all (oneParentPrimeSeedParentCheck 3543122) = true := by
  decide +kernel

private theorem row06_mul000_parent_slice_3249 :
    ((row06_mul000Parents.drop 3249).take 250).all (oneParentPrimeSeedParentCheck 3543122) = true := by
  decide +kernel

private theorem row06_mul000_parent_slice_3499 :
    ((row06_mul000Parents.drop 3499).take 231).all (oneParentPrimeSeedParentCheck 3543122) = true := by
  decide +kernel

private theorem row06_mul000_parent_slice_3730 :
    ((row06_mul000Parents.drop 3730).take 250).all (oneParentPrimeSeedParentCheck 3543122) = true := by
  decide +kernel

private theorem row06_mul000_parent_slice_3980 :
    ((row06_mul000Parents.drop 3980).take 226).all (oneParentPrimeSeedParentCheck 3543122) = true := by
  decide +kernel

private theorem row06_mul000_parent_slice_4206 :
    ((row06_mul000Parents.drop 4206).take 250).all (oneParentPrimeSeedParentCheck 3543122) = true := by
  decide +kernel

private theorem row06_mul000_parent_slice_4456 :
    ((row06_mul000Parents.drop 4456).take 250).all (oneParentPrimeSeedParentCheck 3543122) = true := by
  decide +kernel

private theorem row06_mul000_parent_slice_4706 :
    ((row06_mul000Parents.drop 4706).take 250).all (oneParentPrimeSeedParentCheck 3543122) = true := by
  decide +kernel

private theorem row06_mul000_parent_slice_4956 :
    ((row06_mul000Parents.drop 4956).take 250).all (oneParentPrimeSeedParentCheck 3543122) = true := by
  decide +kernel

private theorem row06_mul000_parent_slice_5206 :
    ((row06_mul000Parents.drop 5206).take 250).all (oneParentPrimeSeedParentCheck 3543122) = true := by
  decide +kernel

private theorem row06_mul000_parent_slice_5456 :
    ((row06_mul000Parents.drop 5456).take 250).all (oneParentPrimeSeedParentCheck 3543122) = true := by
  decide +kernel

private theorem row06_mul000_parent_slice_5706 :
    ((row06_mul000Parents.drop 5706).take 249).all (oneParentPrimeSeedParentCheck 3543122) = true := by
  decide +kernel

private theorem row06_mul000_parent_slice_5955 :
    ((row06_mul000Parents.drop 5955).take 250).all (oneParentPrimeSeedParentCheck 3543122) = true := by
  decide +kernel

private theorem row06_mul000_parent_slice_6205 :
    ((row06_mul000Parents.drop 6205).take 250).all (oneParentPrimeSeedParentCheck 3543122) = true := by
  decide +kernel

private theorem row06_mul000_parent_slice_6455 :
    ((row06_mul000Parents.drop 6455).take 232).all (oneParentPrimeSeedParentCheck 3543122) = true := by
  decide +kernel

private theorem row06_mul000_parent_slice_6687 :
    ((row06_mul000Parents.drop 6687).take 250).all (oneParentPrimeSeedParentCheck 3543122) = true := by
  decide +kernel

private theorem row06_mul000_parent_slice_6937 :
    (row06_mul000Parents.drop 6937).all (oneParentPrimeSeedParentCheck 3543122) = true := by
  decide +kernel

theorem row06_mul000_checked : oneParentPrimeSeedMultiplierCheck 3543122 = true := by
  apply one_parent_prime_seed_multiplier_check_of_parents
  have h6687 : (row06_mul000Parents.drop 6687).all (oneParentPrimeSeedParentCheck 3543122) = true :=
    all_of_take_and_drop row06_mul000_parent_slice_6687 (by
      simpa only [List.drop_drop] using row06_mul000_parent_slice_6937)
  have h6455 : (row06_mul000Parents.drop 6455).all (oneParentPrimeSeedParentCheck 3543122) = true :=
    all_of_take_and_drop row06_mul000_parent_slice_6455 (by
      simpa only [List.drop_drop] using h6687)
  have h6205 : (row06_mul000Parents.drop 6205).all (oneParentPrimeSeedParentCheck 3543122) = true :=
    all_of_take_and_drop row06_mul000_parent_slice_6205 (by
      simpa only [List.drop_drop] using h6455)
  have h5955 : (row06_mul000Parents.drop 5955).all (oneParentPrimeSeedParentCheck 3543122) = true :=
    all_of_take_and_drop row06_mul000_parent_slice_5955 (by
      simpa only [List.drop_drop] using h6205)
  have h5706 : (row06_mul000Parents.drop 5706).all (oneParentPrimeSeedParentCheck 3543122) = true :=
    all_of_take_and_drop row06_mul000_parent_slice_5706 (by
      simpa only [List.drop_drop] using h5955)
  have h5456 : (row06_mul000Parents.drop 5456).all (oneParentPrimeSeedParentCheck 3543122) = true :=
    all_of_take_and_drop row06_mul000_parent_slice_5456 (by
      simpa only [List.drop_drop] using h5706)
  have h5206 : (row06_mul000Parents.drop 5206).all (oneParentPrimeSeedParentCheck 3543122) = true :=
    all_of_take_and_drop row06_mul000_parent_slice_5206 (by
      simpa only [List.drop_drop] using h5456)
  have h4956 : (row06_mul000Parents.drop 4956).all (oneParentPrimeSeedParentCheck 3543122) = true :=
    all_of_take_and_drop row06_mul000_parent_slice_4956 (by
      simpa only [List.drop_drop] using h5206)
  have h4706 : (row06_mul000Parents.drop 4706).all (oneParentPrimeSeedParentCheck 3543122) = true :=
    all_of_take_and_drop row06_mul000_parent_slice_4706 (by
      simpa only [List.drop_drop] using h4956)
  have h4456 : (row06_mul000Parents.drop 4456).all (oneParentPrimeSeedParentCheck 3543122) = true :=
    all_of_take_and_drop row06_mul000_parent_slice_4456 (by
      simpa only [List.drop_drop] using h4706)
  have h4206 : (row06_mul000Parents.drop 4206).all (oneParentPrimeSeedParentCheck 3543122) = true :=
    all_of_take_and_drop row06_mul000_parent_slice_4206 (by
      simpa only [List.drop_drop] using h4456)
  have h3980 : (row06_mul000Parents.drop 3980).all (oneParentPrimeSeedParentCheck 3543122) = true :=
    all_of_take_and_drop row06_mul000_parent_slice_3980 (by
      simpa only [List.drop_drop] using h4206)
  have h3730 : (row06_mul000Parents.drop 3730).all (oneParentPrimeSeedParentCheck 3543122) = true :=
    all_of_take_and_drop row06_mul000_parent_slice_3730 (by
      simpa only [List.drop_drop] using h3980)
  have h3499 : (row06_mul000Parents.drop 3499).all (oneParentPrimeSeedParentCheck 3543122) = true :=
    all_of_take_and_drop row06_mul000_parent_slice_3499 (by
      simpa only [List.drop_drop] using h3730)
  have h3249 : (row06_mul000Parents.drop 3249).all (oneParentPrimeSeedParentCheck 3543122) = true :=
    all_of_take_and_drop row06_mul000_parent_slice_3249 (by
      simpa only [List.drop_drop] using h3499)
  have h2999 : (row06_mul000Parents.drop 2999).all (oneParentPrimeSeedParentCheck 3543122) = true :=
    all_of_take_and_drop row06_mul000_parent_slice_2999 (by
      simpa only [List.drop_drop] using h3249)
  have h2749 : (row06_mul000Parents.drop 2749).all (oneParentPrimeSeedParentCheck 3543122) = true :=
    all_of_take_and_drop row06_mul000_parent_slice_2749 (by
      simpa only [List.drop_drop] using h2999)
  have h2499 : (row06_mul000Parents.drop 2499).all (oneParentPrimeSeedParentCheck 3543122) = true :=
    all_of_take_and_drop row06_mul000_parent_slice_2499 (by
      simpa only [List.drop_drop] using h2749)
  have h2249 : (row06_mul000Parents.drop 2249).all (oneParentPrimeSeedParentCheck 3543122) = true :=
    all_of_take_and_drop row06_mul000_parent_slice_2249 (by
      simpa only [List.drop_drop] using h2499)
  have h2000 : (row06_mul000Parents.drop 2000).all (oneParentPrimeSeedParentCheck 3543122) = true :=
    all_of_take_and_drop row06_mul000_parent_slice_2000 (by
      simpa only [List.drop_drop] using h2249)
  have h1750 : (row06_mul000Parents.drop 1750).all (oneParentPrimeSeedParentCheck 3543122) = true :=
    all_of_take_and_drop row06_mul000_parent_slice_1750 (by
      simpa only [List.drop_drop] using h2000)
  have h1500 : (row06_mul000Parents.drop 1500).all (oneParentPrimeSeedParentCheck 3543122) = true :=
    all_of_take_and_drop row06_mul000_parent_slice_1500 (by
      simpa only [List.drop_drop] using h1750)
  have h1250 : (row06_mul000Parents.drop 1250).all (oneParentPrimeSeedParentCheck 3543122) = true :=
    all_of_take_and_drop row06_mul000_parent_slice_1250 (by
      simpa only [List.drop_drop] using h1500)
  have h1000 : (row06_mul000Parents.drop 1000).all (oneParentPrimeSeedParentCheck 3543122) = true :=
    all_of_take_and_drop row06_mul000_parent_slice_1000 (by
      simpa only [List.drop_drop] using h1250)
  have h0750 : (row06_mul000Parents.drop 750).all (oneParentPrimeSeedParentCheck 3543122) = true :=
    all_of_take_and_drop row06_mul000_parent_slice_0750 (by
      simpa only [List.drop_drop] using h1000)
  have h0500 : (row06_mul000Parents.drop 500).all (oneParentPrimeSeedParentCheck 3543122) = true :=
    all_of_take_and_drop row06_mul000_parent_slice_0500 (by
      simpa only [List.drop_drop] using h0750)
  have h0250 : (row06_mul000Parents.drop 250).all (oneParentPrimeSeedParentCheck 3543122) = true :=
    all_of_take_and_drop row06_mul000_parent_slice_0250 (by
      simpa only [List.drop_drop] using h0500)
  have h0000 : (row06_mul000Parents.drop 0).all (oneParentPrimeSeedParentCheck 3543122) = true :=
    all_of_take_and_drop row06_mul000_parent_slice_0000 (by
      simpa only [List.drop_drop] using h0250)
  simpa only [List.drop_zero, row06_mul000Parents] using h0000

end OMA.Erdos1052Z11NearOneParentPrimeSeedRows
