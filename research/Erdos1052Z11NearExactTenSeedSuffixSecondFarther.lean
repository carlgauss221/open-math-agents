import Erdos1052Z11NearExactTenSeedSuffixSecondFarther000
import Erdos1052Z11NearExactTenSeedSuffixSecondFarther001
import Erdos1052Z11NearExactTenSeedSuffixSecondFarther002
import Erdos1052Z11NearExactTenSeedSuffixSecondFarther003
import Erdos1052Z11NearExactTenSeedSuffixSecondFarther004
import Erdos1052Z11NearExactTenSeedSuffixSecondFarther005
import Erdos1052Z11NearExactTenSeedSuffixSecondFarther006
import Erdos1052Z11NearExactTenSeedSuffixSecondFarther007
import Erdos1052Z11NearExactTenSeedSuffixSecondFarther008
import Erdos1052Z11NearExactTenSeedSuffixSecondFarther009
import Erdos1052Z11NearExactTenSeedSuffixSecondFarther010
import Erdos1052Z11NearExactTenSeedSuffixSecondFarther011
import Erdos1052Z11NearExactTenSeedSuffixSecondFarther012
import Erdos1052Z11NearExactTenSeedSuffixSecondFarther013
import Erdos1052Z11NearExactTenSeedSuffixSecondFarther014
import Erdos1052Z11NearExactTenSeedSuffixSecondFarther015
import Erdos1052Z11NearExactTenSeedSuffixSecondFarther016
import Erdos1052Z11NearExactTenSeedSuffixSecondFarther017
import Erdos1052Z11NearExactTenSeedSuffixSecondFarther018
import Erdos1052Z11NearExactTenSeedSuffixSecondFarther019
import Erdos1052Z11NearExactTenSeedSuffixSecondFarther020
import Erdos1052Z11NearExactTenSeedSuffixSecondFarther021
import Erdos1052Z11NearExactTenSeedSuffixSecondFarther022
import Erdos1052Z11NearExactTenSeedSuffixSecondFarther023
import Erdos1052Z11NearExactTenSeedSuffixSecondFarther024
import Erdos1052Z11NearExactTenSeedSuffixSecondFarther025
import Erdos1052Z11NearExactTenSeedSuffixSecondFarther026
import Erdos1052Z11NearExactTenSeedSuffixSecondFarther027
import Erdos1052Z11NearExactTenSeedSuffixSecondFarther028
import Erdos1052Z11NearExactTenSeedSuffixSecondFarther029
import Erdos1052Z11NearExactTenSeedSuffixSecondFarther030
import Erdos1052Z11NearExactTenSeedSuffixSecondFarther031
import Erdos1052Z11NearExactTenSeedSuffixSecondFarther032

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

theorem seed_suffix_check_secondFarther (row : SeedHeadRow)
    (hRow : row ∈ seedHeadRows 57541523968855453 40509232342592651263) :
    fullHeadCheck 57541523968855453 40509232342592651263 row = true := by
  have hAll : (seedHeadRows 57541523968855453 40509232342592651263).all (fullHeadCheck 57541523968855453 40509232342592651263) = true := by
    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 0).all (fullHeadCheck 57541523968855453 40509232342592651263) = true

    refine all_of_verified_slice secondFarther_suffix_slice_000 ?_

    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 4).all (fullHeadCheck 57541523968855453 40509232342592651263) = true

    refine all_of_verified_slice secondFarther_suffix_slice_001 ?_

    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 10).all (fullHeadCheck 57541523968855453 40509232342592651263) = true

    refine all_of_verified_slice secondFarther_suffix_slice_002 ?_

    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 17).all (fullHeadCheck 57541523968855453 40509232342592651263) = true

    refine all_of_verified_slice secondFarther_suffix_slice_003 ?_

    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 19).all (fullHeadCheck 57541523968855453 40509232342592651263) = true

    refine all_of_verified_slice secondFarther_suffix_slice_004 ?_

    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 24).all (fullHeadCheck 57541523968855453 40509232342592651263) = true

    refine all_of_verified_slice secondFarther_suffix_slice_005 ?_

    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 29).all (fullHeadCheck 57541523968855453 40509232342592651263) = true

    refine all_of_verified_slice secondFarther_suffix_slice_006 ?_

    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 40).all (fullHeadCheck 57541523968855453 40509232342592651263) = true

    refine all_of_verified_slice secondFarther_suffix_slice_007 ?_

    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 55).all (fullHeadCheck 57541523968855453 40509232342592651263) = true

    refine all_of_verified_slice secondFarther_suffix_slice_008 ?_

    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 60).all (fullHeadCheck 57541523968855453 40509232342592651263) = true

    refine all_of_verified_slice secondFarther_suffix_slice_009 ?_

    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 66).all (fullHeadCheck 57541523968855453 40509232342592651263) = true

    refine all_of_verified_slice secondFarther_suffix_slice_010 ?_

    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 68).all (fullHeadCheck 57541523968855453 40509232342592651263) = true

    refine all_of_verified_slice secondFarther_suffix_slice_011 ?_

    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 71).all (fullHeadCheck 57541523968855453 40509232342592651263) = true

    refine all_of_verified_slice secondFarther_suffix_slice_012 ?_

    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 76).all (fullHeadCheck 57541523968855453 40509232342592651263) = true

    refine all_of_verified_slice secondFarther_suffix_slice_013 ?_

    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 78).all (fullHeadCheck 57541523968855453 40509232342592651263) = true

    refine all_of_verified_slice secondFarther_suffix_slice_014 ?_

    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 83).all (fullHeadCheck 57541523968855453 40509232342592651263) = true

    refine all_of_verified_slice secondFarther_suffix_slice_015 ?_

    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 90).all (fullHeadCheck 57541523968855453 40509232342592651263) = true

    refine all_of_verified_slice secondFarther_suffix_slice_016 ?_

    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 97).all (fullHeadCheck 57541523968855453 40509232342592651263) = true

    refine all_of_verified_slice secondFarther_suffix_slice_017 ?_

    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 101).all (fullHeadCheck 57541523968855453 40509232342592651263) = true

    refine all_of_verified_slice secondFarther_suffix_slice_018 ?_

    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 116).all (fullHeadCheck 57541523968855453 40509232342592651263) = true

    refine all_of_verified_slice secondFarther_suffix_slice_019 ?_

    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 126).all (fullHeadCheck 57541523968855453 40509232342592651263) = true

    refine all_of_verified_slice secondFarther_suffix_slice_020 ?_

    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 128).all (fullHeadCheck 57541523968855453 40509232342592651263) = true

    refine all_of_verified_slice secondFarther_suffix_slice_021 ?_

    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 130).all (fullHeadCheck 57541523968855453 40509232342592651263) = true

    refine all_of_verified_slice secondFarther_suffix_slice_022 ?_

    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 132).all (fullHeadCheck 57541523968855453 40509232342592651263) = true

    refine all_of_verified_slice secondFarther_suffix_slice_023 ?_

    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 135).all (fullHeadCheck 57541523968855453 40509232342592651263) = true

    refine all_of_verified_slice secondFarther_suffix_slice_024 ?_

    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 140).all (fullHeadCheck 57541523968855453 40509232342592651263) = true

    refine all_of_verified_slice secondFarther_suffix_slice_025 ?_

    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 142).all (fullHeadCheck 57541523968855453 40509232342592651263) = true

    refine all_of_verified_slice secondFarther_suffix_slice_026 ?_

    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 148).all (fullHeadCheck 57541523968855453 40509232342592651263) = true

    refine all_of_verified_slice secondFarther_suffix_slice_027 ?_

    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 163).all (fullHeadCheck 57541523968855453 40509232342592651263) = true

    refine all_of_verified_slice secondFarther_suffix_slice_028 ?_

    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 167).all (fullHeadCheck 57541523968855453 40509232342592651263) = true

    refine all_of_verified_slice secondFarther_suffix_slice_029 ?_

    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 174).all (fullHeadCheck 57541523968855453 40509232342592651263) = true

    refine all_of_verified_slice secondFarther_suffix_slice_030 ?_

    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 191).all (fullHeadCheck 57541523968855453 40509232342592651263) = true

    refine all_of_verified_slice secondFarther_suffix_slice_031 ?_

    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 197).all (fullHeadCheck 57541523968855453 40509232342592651263) = true

    refine all_of_verified_slice secondFarther_suffix_slice_032 ?_

    change ((seedHeadRows 57541523968855453 40509232342592651263).drop 213).all (fullHeadCheck 57541523968855453 40509232342592651263) = true

    decide +kernel
  exact List.all_eq_true.mp hAll row hRow

#print axioms seed_suffix_check_secondFarther

end OMA.Erdos1052Z11NearExactTenSeedTraversal
