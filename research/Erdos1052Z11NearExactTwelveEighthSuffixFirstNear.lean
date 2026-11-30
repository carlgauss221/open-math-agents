import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear000
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear001
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear002
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear003
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear004
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear005
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear006
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear007
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear008
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear009
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear010
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear011
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear012
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear013
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear014
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear015
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear016
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear017
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear018
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear019
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear020
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear021
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear022
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear023
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear024
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear025
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear026
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear027
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear028
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear029
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear030
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear031
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear032
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear033
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear034
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear035
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear036
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear037
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear038
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear039
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear040
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear041
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear042
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear043
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear044
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear045
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear046
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear047
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear048
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear049
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear050
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear051
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear052
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear053
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear054
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear055
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear056
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear057

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

theorem eighth_suffix_check_firstNear (row : SeedHeadRow) (hRow : row ∈ seedHeadRows 57541523965341613 25364273089539473407) :
    eighthHeadCheck 57541523965341613 25364273089539473407 row = true := by
  have hAll : (seedHeadRows 57541523965341613 25364273089539473407).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 0).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_000 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 8).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_001 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 11).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_002 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 20).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_003 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 39).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_004 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 46).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_005 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 55).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_006 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 63).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_007 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 73).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_008 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 80).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_009 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 89).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_010 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 99).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_011 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 109).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_012 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 122).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_013 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 131).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_014 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 139).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_015 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 149).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_016 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 152).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_017 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 157).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_018 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 166).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_019 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 173).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_020 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 182).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_021 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 192).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_022 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 197).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_023 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 208).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_024 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 214).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_025 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 226).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_026 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 236).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_027 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 246).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_028 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 260).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_029 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 280).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_030 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 284).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_031 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 294).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_032 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 298).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_033 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 308).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_034 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 314).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_035 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 319).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_036 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 329).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_037 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 335).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_038 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 344).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_039 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 354).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_040 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 364).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_041 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 373).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_042 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 384).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_043 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 399).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_044 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 408).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_045 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 413).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_046 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 423).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_047 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 436).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_048 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 453).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_049 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 465).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_050 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 474).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_051 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 487).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_052 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 503).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_053 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 511).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_054 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 524).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_055 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 543).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_056 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 565).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    refine all_of_verified_slice firstNear_suffix_slice_057 ?_
    change ((seedHeadRows 57541523965341613 25364273089539473407).drop 575).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true
    decide +kernel
  exact List.all_eq_true.mp hAll row hRow

#print axioms eighth_suffix_check_firstNear

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
