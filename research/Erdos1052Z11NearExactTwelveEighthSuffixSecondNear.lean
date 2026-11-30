import Erdos1052Z11NearExactTwelveEighthSuffixSecondNear000
import Erdos1052Z11NearExactTwelveEighthSuffixSecondNear001
import Erdos1052Z11NearExactTwelveEighthSuffixSecondNear002
import Erdos1052Z11NearExactTwelveEighthSuffixSecondNear003
import Erdos1052Z11NearExactTwelveEighthSuffixSecondNear004
import Erdos1052Z11NearExactTwelveEighthSuffixSecondNear005
import Erdos1052Z11NearExactTwelveEighthSuffixSecondNear006
import Erdos1052Z11NearExactTwelveEighthSuffixSecondNear007
import Erdos1052Z11NearExactTwelveEighthSuffixSecondNear008
import Erdos1052Z11NearExactTwelveEighthSuffixSecondNear009
import Erdos1052Z11NearExactTwelveEighthSuffixSecondNear010
import Erdos1052Z11NearExactTwelveEighthSuffixSecondNear011
import Erdos1052Z11NearExactTwelveEighthSuffixSecondNear012
import Erdos1052Z11NearExactTwelveEighthSuffixSecondNear013
import Erdos1052Z11NearExactTwelveEighthSuffixSecondNear014
import Erdos1052Z11NearExactTwelveEighthSuffixSecondNear015
import Erdos1052Z11NearExactTwelveEighthSuffixSecondNear016
import Erdos1052Z11NearExactTwelveEighthSuffixSecondNear017
import Erdos1052Z11NearExactTwelveEighthSuffixSecondNear018
import Erdos1052Z11NearExactTwelveEighthSuffixSecondNear019
import Erdos1052Z11NearExactTwelveEighthSuffixSecondNear020
import Erdos1052Z11NearExactTwelveEighthSuffixSecondNear021
import Erdos1052Z11NearExactTwelveEighthSuffixSecondNear022
import Erdos1052Z11NearExactTwelveEighthSuffixSecondNear023
import Erdos1052Z11NearExactTwelveEighthSuffixSecondNear024
import Erdos1052Z11NearExactTwelveEighthSuffixSecondNear025
import Erdos1052Z11NearExactTwelveEighthSuffixSecondNear026
import Erdos1052Z11NearExactTwelveEighthSuffixSecondNear027
import Erdos1052Z11NearExactTwelveEighthSuffixSecondNear028
import Erdos1052Z11NearExactTwelveEighthSuffixSecondNear029
import Erdos1052Z11NearExactTwelveEighthSuffixSecondNear030
import Erdos1052Z11NearExactTwelveEighthSuffixSecondNear031
import Erdos1052Z11NearExactTwelveEighthSuffixSecondNear032
import Erdos1052Z11NearExactTwelveEighthSuffixSecondNear033
import Erdos1052Z11NearExactTwelveEighthSuffixSecondNear034

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

theorem eighth_suffix_check_secondNear (row : SeedHeadRow) (hRow : row ∈ seedHeadRows 57541523968855453 25364273089539473407) :
    eighthHeadCheck 57541523968855453 25364273089539473407 row = true := by
  have hAll : (seedHeadRows 57541523968855453 25364273089539473407).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true := by
    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 0).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true
    refine all_of_verified_slice secondNear_suffix_slice_000 ?_
    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 12).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true
    refine all_of_verified_slice secondNear_suffix_slice_001 ?_
    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 20).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true
    refine all_of_verified_slice secondNear_suffix_slice_002 ?_
    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 33).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true
    refine all_of_verified_slice secondNear_suffix_slice_003 ?_
    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 42).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true
    refine all_of_verified_slice secondNear_suffix_slice_004 ?_
    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 52).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true
    refine all_of_verified_slice secondNear_suffix_slice_005 ?_
    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 64).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true
    refine all_of_verified_slice secondNear_suffix_slice_006 ?_
    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 76).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true
    refine all_of_verified_slice secondNear_suffix_slice_007 ?_
    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 86).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true
    refine all_of_verified_slice secondNear_suffix_slice_008 ?_
    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 95).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true
    refine all_of_verified_slice secondNear_suffix_slice_009 ?_
    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 101).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true
    refine all_of_verified_slice secondNear_suffix_slice_010 ?_
    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 111).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true
    refine all_of_verified_slice secondNear_suffix_slice_011 ?_
    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 122).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true
    refine all_of_verified_slice secondNear_suffix_slice_012 ?_
    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 133).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true
    refine all_of_verified_slice secondNear_suffix_slice_013 ?_
    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 141).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true
    refine all_of_verified_slice secondNear_suffix_slice_014 ?_
    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 158).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true
    refine all_of_verified_slice secondNear_suffix_slice_015 ?_
    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 169).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true
    refine all_of_verified_slice secondNear_suffix_slice_016 ?_
    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 186).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true
    refine all_of_verified_slice secondNear_suffix_slice_017 ?_
    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 205).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true
    refine all_of_verified_slice secondNear_suffix_slice_018 ?_
    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 212).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true
    refine all_of_verified_slice secondNear_suffix_slice_019 ?_
    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 223).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true
    refine all_of_verified_slice secondNear_suffix_slice_020 ?_
    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 234).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true
    refine all_of_verified_slice secondNear_suffix_slice_021 ?_
    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 242).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true
    refine all_of_verified_slice secondNear_suffix_slice_022 ?_
    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 251).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true
    refine all_of_verified_slice secondNear_suffix_slice_023 ?_
    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 262).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true
    refine all_of_verified_slice secondNear_suffix_slice_024 ?_
    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 274).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true
    refine all_of_verified_slice secondNear_suffix_slice_025 ?_
    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 288).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true
    refine all_of_verified_slice secondNear_suffix_slice_026 ?_
    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 304).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true
    refine all_of_verified_slice secondNear_suffix_slice_027 ?_
    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 314).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true
    refine all_of_verified_slice secondNear_suffix_slice_028 ?_
    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 325).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true
    refine all_of_verified_slice secondNear_suffix_slice_029 ?_
    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 341).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true
    refine all_of_verified_slice secondNear_suffix_slice_030 ?_
    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 360).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true
    refine all_of_verified_slice secondNear_suffix_slice_031 ?_
    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 374).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true
    refine all_of_verified_slice secondNear_suffix_slice_032 ?_
    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 390).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true
    refine all_of_verified_slice secondNear_suffix_slice_033 ?_
    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 409).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true
    refine all_of_verified_slice secondNear_suffix_slice_034 ?_
    change ((seedHeadRows 57541523968855453 25364273089539473407).drop 434).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true
    decide +kernel
  exact List.all_eq_true.mp hAll row hRow

#print axioms eighth_suffix_check_secondNear

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
