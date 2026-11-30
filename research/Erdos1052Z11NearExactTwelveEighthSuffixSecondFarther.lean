import Erdos1052Z11NearExactTwelveEighthSuffixSecondFarther000
import Erdos1052Z11NearExactTwelveEighthSuffixSecondFarther001
import Erdos1052Z11NearExactTwelveEighthSuffixSecondFarther002
import Erdos1052Z11NearExactTwelveEighthSuffixSecondFarther003
import Erdos1052Z11NearExactTwelveEighthSuffixSecondFarther004
import Erdos1052Z11NearExactTwelveEighthSuffixSecondFarther005
import Erdos1052Z11NearExactTwelveEighthSuffixSecondFarther006
import Erdos1052Z11NearExactTwelveEighthSuffixSecondFarther007
import Erdos1052Z11NearExactTwelveEighthSuffixSecondFarther008
import Erdos1052Z11NearExactTwelveEighthSuffixSecondFarther009
import Erdos1052Z11NearExactTwelveEighthSuffixSecondFarther010
import Erdos1052Z11NearExactTwelveEighthSuffixSecondFarther011
import Erdos1052Z11NearExactTwelveEighthSuffixSecondFarther012
import Erdos1052Z11NearExactTwelveEighthSuffixSecondFarther013
import Erdos1052Z11NearExactTwelveEighthSuffixSecondFarther014
import Erdos1052Z11NearExactTwelveEighthSuffixSecondFarther015
import Erdos1052Z11NearExactTwelveEighthSuffixSecondFarther016
import Erdos1052Z11NearExactTwelveEighthSuffixSecondFarther017

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

theorem eighth_suffix_check_secondFarther (row : SeedHeadRow) (hRow : row ∈ seedHeadRows 57541523968855453 40509232342592651263) :
    eighthHeadCheck 57541523968855453 40509232342592651263 row = true := by
  have hAll : (seedHeadRows 57541523968855453 40509232342592651263).all (eighthHeadCheck 57541523968855453 40509232342592651263) = true := by
    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 0).all (eighthHeadCheck 57541523968855453 40509232342592651263) = true
    refine all_of_verified_slice secondFarther_suffix_slice_000 ?_
    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 14).all (eighthHeadCheck 57541523968855453 40509232342592651263) = true
    refine all_of_verified_slice secondFarther_suffix_slice_001 ?_
    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 22).all (eighthHeadCheck 57541523968855453 40509232342592651263) = true
    refine all_of_verified_slice secondFarther_suffix_slice_002 ?_
    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 37).all (eighthHeadCheck 57541523968855453 40509232342592651263) = true
    refine all_of_verified_slice secondFarther_suffix_slice_003 ?_
    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 56).all (eighthHeadCheck 57541523968855453 40509232342592651263) = true
    refine all_of_verified_slice secondFarther_suffix_slice_004 ?_
    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 67).all (eighthHeadCheck 57541523968855453 40509232342592651263) = true
    refine all_of_verified_slice secondFarther_suffix_slice_005 ?_
    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 75).all (eighthHeadCheck 57541523968855453 40509232342592651263) = true
    refine all_of_verified_slice secondFarther_suffix_slice_006 ?_
    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 81).all (eighthHeadCheck 57541523968855453 40509232342592651263) = true
    refine all_of_verified_slice secondFarther_suffix_slice_007 ?_
    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 96).all (eighthHeadCheck 57541523968855453 40509232342592651263) = true
    refine all_of_verified_slice secondFarther_suffix_slice_008 ?_
    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 107).all (eighthHeadCheck 57541523968855453 40509232342592651263) = true
    refine all_of_verified_slice secondFarther_suffix_slice_009 ?_
    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 126).all (eighthHeadCheck 57541523968855453 40509232342592651263) = true
    refine all_of_verified_slice secondFarther_suffix_slice_010 ?_
    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 132).all (eighthHeadCheck 57541523968855453 40509232342592651263) = true
    refine all_of_verified_slice secondFarther_suffix_slice_011 ?_
    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 140).all (eighthHeadCheck 57541523968855453 40509232342592651263) = true
    refine all_of_verified_slice secondFarther_suffix_slice_012 ?_
    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 147).all (eighthHeadCheck 57541523968855453 40509232342592651263) = true
    refine all_of_verified_slice secondFarther_suffix_slice_013 ?_
    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 163).all (eighthHeadCheck 57541523968855453 40509232342592651263) = true
    refine all_of_verified_slice secondFarther_suffix_slice_014 ?_
    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 173).all (eighthHeadCheck 57541523968855453 40509232342592651263) = true
    refine all_of_verified_slice secondFarther_suffix_slice_015 ?_
    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 191).all (eighthHeadCheck 57541523968855453 40509232342592651263) = true
    refine all_of_verified_slice secondFarther_suffix_slice_016 ?_
    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 206).all (eighthHeadCheck 57541523968855453 40509232342592651263) = true
    refine all_of_verified_slice secondFarther_suffix_slice_017 ?_
    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 213).all (eighthHeadCheck 57541523968855453 40509232342592651263) = true
    decide +kernel
  exact List.all_eq_true.mp hAll row hRow

#print axioms eighth_suffix_check_secondFarther

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
