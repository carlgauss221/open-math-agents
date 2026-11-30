import Erdos1052Z11NearExactTenSeedSuffixSecondNear000
import Erdos1052Z11NearExactTenSeedSuffixSecondNear001
import Erdos1052Z11NearExactTenSeedSuffixSecondNear002
import Erdos1052Z11NearExactTenSeedSuffixSecondNear003
import Erdos1052Z11NearExactTenSeedSuffixSecondNear004
import Erdos1052Z11NearExactTenSeedSuffixSecondNear005
import Erdos1052Z11NearExactTenSeedSuffixSecondNear006
import Erdos1052Z11NearExactTenSeedSuffixSecondNear007
import Erdos1052Z11NearExactTenSeedSuffixSecondNear008
import Erdos1052Z11NearExactTenSeedSuffixSecondNear009
import Erdos1052Z11NearExactTenSeedSuffixSecondNear010
import Erdos1052Z11NearExactTenSeedSuffixSecondNear011
import Erdos1052Z11NearExactTenSeedSuffixSecondNear012
import Erdos1052Z11NearExactTenSeedSuffixSecondNear013
import Erdos1052Z11NearExactTenSeedSuffixSecondNear014
import Erdos1052Z11NearExactTenSeedSuffixSecondNear015
import Erdos1052Z11NearExactTenSeedSuffixSecondNear016
import Erdos1052Z11NearExactTenSeedSuffixSecondNear017
import Erdos1052Z11NearExactTenSeedSuffixSecondNear018
import Erdos1052Z11NearExactTenSeedSuffixSecondNear019
import Erdos1052Z11NearExactTenSeedSuffixSecondNear020
import Erdos1052Z11NearExactTenSeedSuffixSecondNear021
import Erdos1052Z11NearExactTenSeedSuffixSecondNear022
import Erdos1052Z11NearExactTenSeedSuffixSecondNear023
import Erdos1052Z11NearExactTenSeedSuffixSecondNear024
import Erdos1052Z11NearExactTenSeedSuffixSecondNear025
import Erdos1052Z11NearExactTenSeedSuffixSecondNear026
import Erdos1052Z11NearExactTenSeedSuffixSecondNear027
import Erdos1052Z11NearExactTenSeedSuffixSecondNear028
import Erdos1052Z11NearExactTenSeedSuffixSecondNear029
import Erdos1052Z11NearExactTenSeedSuffixSecondNear030
import Erdos1052Z11NearExactTenSeedSuffixSecondNear031
import Erdos1052Z11NearExactTenSeedSuffixSecondNear032
import Erdos1052Z11NearExactTenSeedSuffixSecondNear033
import Erdos1052Z11NearExactTenSeedSuffixSecondNear034
import Erdos1052Z11NearExactTenSeedSuffixSecondNear035
import Erdos1052Z11NearExactTenSeedSuffixSecondNear036
import Erdos1052Z11NearExactTenSeedSuffixSecondNear037
import Erdos1052Z11NearExactTenSeedSuffixSecondNear038
import Erdos1052Z11NearExactTenSeedSuffixSecondNear039
import Erdos1052Z11NearExactTenSeedSuffixSecondNear040
import Erdos1052Z11NearExactTenSeedSuffixSecondNear041
import Erdos1052Z11NearExactTenSeedSuffixSecondNear042
import Erdos1052Z11NearExactTenSeedSuffixSecondNear043
import Erdos1052Z11NearExactTenSeedSuffixSecondNear044
import Erdos1052Z11NearExactTenSeedSuffixSecondNear045
import Erdos1052Z11NearExactTenSeedSuffixSecondNear046
import Erdos1052Z11NearExactTenSeedSuffixSecondNear047
import Erdos1052Z11NearExactTenSeedSuffixSecondNear048
import Erdos1052Z11NearExactTenSeedSuffixSecondNear049
import Erdos1052Z11NearExactTenSeedSuffixSecondNear050
import Erdos1052Z11NearExactTenSeedSuffixSecondNear051
import Erdos1052Z11NearExactTenSeedSuffixSecondNear052
import Erdos1052Z11NearExactTenSeedSuffixSecondNear053
import Erdos1052Z11NearExactTenSeedSuffixSecondNear054
import Erdos1052Z11NearExactTenSeedSuffixSecondNear055
import Erdos1052Z11NearExactTenSeedSuffixSecondNear056

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

theorem seed_suffix_check_secondNear (row : SeedHeadRow)
    (hRow : row ∈ seedHeadRows 57541523968855453 25364273089539473407) :
    fullHeadCheck 57541523968855453 25364273089539473407 row = true := by
  have hAll : (seedHeadRows 57541523968855453 25364273089539473407).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 0).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_000 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 3).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_001 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 11).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_002 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 16).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_003 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 21).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_004 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 28).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_005 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 34).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_006 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 36).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_007 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 44).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_008 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 52).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_009 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 61).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_010 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 68).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_011 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 75).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_012 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 81).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_013 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 83).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_014 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 87).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_015 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 93).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_016 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 95).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_017 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 99).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_018 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 106).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_019 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 110).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_020 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 115).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_021 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 122).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_022 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 127).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_023 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 135).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_024 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 141).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_025 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 154).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_026 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 160).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_027 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 171).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_028 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 185).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_029 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 204).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_030 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 206).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_031 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 211).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_032 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 221).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_033 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 230).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_034 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 234).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_035 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 237).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_036 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 246).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_037 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 249).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_038 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 254).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_039 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 262).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_040 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 271).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_041 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 276).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_042 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 287).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_043 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 293).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_044 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 304).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_045 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 312).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_046 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 315).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_047 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 323).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_048 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 330).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_049 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 344).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_050 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 359).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_051 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 367).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_052 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 383).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_053 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 391).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_054 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 409).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_055 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 432).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    refine all_of_verified_slice secondNear_suffix_slice_056 ?_

    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 434).all (fullHeadCheck 57541523968855453 25364273089539473407) = true

    decide +kernel
  exact List.all_eq_true.mp hAll row hRow

#print axioms seed_suffix_check_secondNear

end OMA.Erdos1052Z11NearExactTenSeedTraversal
