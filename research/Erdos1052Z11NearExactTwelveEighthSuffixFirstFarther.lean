import Erdos1052Z11NearExactTwelveEighthSuffixFirstFarther000
import Erdos1052Z11NearExactTwelveEighthSuffixFirstFarther001
import Erdos1052Z11NearExactTwelveEighthSuffixFirstFarther002
import Erdos1052Z11NearExactTwelveEighthSuffixFirstFarther003
import Erdos1052Z11NearExactTwelveEighthSuffixFirstFarther004
import Erdos1052Z11NearExactTwelveEighthSuffixFirstFarther005
import Erdos1052Z11NearExactTwelveEighthSuffixFirstFarther006
import Erdos1052Z11NearExactTwelveEighthSuffixFirstFarther007
import Erdos1052Z11NearExactTwelveEighthSuffixFirstFarther008
import Erdos1052Z11NearExactTwelveEighthSuffixFirstFarther009
import Erdos1052Z11NearExactTwelveEighthSuffixFirstFarther010
import Erdos1052Z11NearExactTwelveEighthSuffixFirstFarther011
import Erdos1052Z11NearExactTwelveEighthSuffixFirstFarther012
import Erdos1052Z11NearExactTwelveEighthSuffixFirstFarther013
import Erdos1052Z11NearExactTwelveEighthSuffixFirstFarther014
import Erdos1052Z11NearExactTwelveEighthSuffixFirstFarther015
import Erdos1052Z11NearExactTwelveEighthSuffixFirstFarther016
import Erdos1052Z11NearExactTwelveEighthSuffixFirstFarther017
import Erdos1052Z11NearExactTwelveEighthSuffixFirstFarther018
import Erdos1052Z11NearExactTwelveEighthSuffixFirstFarther019
import Erdos1052Z11NearExactTwelveEighthSuffixFirstFarther020
import Erdos1052Z11NearExactTwelveEighthSuffixFirstFarther021
import Erdos1052Z11NearExactTwelveEighthSuffixFirstFarther022
import Erdos1052Z11NearExactTwelveEighthSuffixFirstFarther023
import Erdos1052Z11NearExactTwelveEighthSuffixFirstFarther024
import Erdos1052Z11NearExactTwelveEighthSuffixFirstFarther025
import Erdos1052Z11NearExactTwelveEighthSuffixFirstFarther026
import Erdos1052Z11NearExactTwelveEighthSuffixFirstFarther027
import Erdos1052Z11NearExactTwelveEighthSuffixFirstFarther028
import Erdos1052Z11NearExactTwelveEighthSuffixFirstFarther029
import Erdos1052Z11NearExactTwelveEighthSuffixFirstFarther030

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

theorem eighth_suffix_check_firstFarther (row : SeedHeadRow) (hRow : row ∈ seedHeadRows 57541523965341613 40509232342592651263) :
    eighthHeadCheck 57541523965341613 40509232342592651263 row = true := by
  have hAll : (seedHeadRows 57541523965341613 40509232342592651263).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true := by
    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 0).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true
    refine all_of_verified_slice firstFarther_suffix_slice_000 ?_
    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 8).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true
    refine all_of_verified_slice firstFarther_suffix_slice_001 ?_
    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 19).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true
    refine all_of_verified_slice firstFarther_suffix_slice_002 ?_
    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 28).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true
    refine all_of_verified_slice firstFarther_suffix_slice_003 ?_
    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 39).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true
    refine all_of_verified_slice firstFarther_suffix_slice_004 ?_
    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 50).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true
    refine all_of_verified_slice firstFarther_suffix_slice_005 ?_
    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 67).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true
    refine all_of_verified_slice firstFarther_suffix_slice_006 ?_
    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 77).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true
    refine all_of_verified_slice firstFarther_suffix_slice_007 ?_
    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 85).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true
    refine all_of_verified_slice firstFarther_suffix_slice_008 ?_
    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 89).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true
    refine all_of_verified_slice firstFarther_suffix_slice_009 ?_
    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 97).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true
    refine all_of_verified_slice firstFarther_suffix_slice_010 ?_
    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 100).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true
    refine all_of_verified_slice firstFarther_suffix_slice_011 ?_
    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 108).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true
    refine all_of_verified_slice firstFarther_suffix_slice_012 ?_
    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 119).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true
    refine all_of_verified_slice firstFarther_suffix_slice_013 ?_
    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 123).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true
    refine all_of_verified_slice firstFarther_suffix_slice_014 ?_
    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 144).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true
    refine all_of_verified_slice firstFarther_suffix_slice_015 ?_
    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 157).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true
    refine all_of_verified_slice firstFarther_suffix_slice_016 ?_
    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 166).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true
    refine all_of_verified_slice firstFarther_suffix_slice_017 ?_
    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 174).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true
    refine all_of_verified_slice firstFarther_suffix_slice_018 ?_
    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 178).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true
    refine all_of_verified_slice firstFarther_suffix_slice_019 ?_
    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 185).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true
    refine all_of_verified_slice firstFarther_suffix_slice_020 ?_
    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 188).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true
    refine all_of_verified_slice firstFarther_suffix_slice_021 ?_
    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 196).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true
    refine all_of_verified_slice firstFarther_suffix_slice_022 ?_
    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 214).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true
    refine all_of_verified_slice firstFarther_suffix_slice_023 ?_
    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 220).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true
    refine all_of_verified_slice firstFarther_suffix_slice_024 ?_
    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 228).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true
    refine all_of_verified_slice firstFarther_suffix_slice_025 ?_
    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 241).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true
    refine all_of_verified_slice firstFarther_suffix_slice_026 ?_
    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 255).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true
    refine all_of_verified_slice firstFarther_suffix_slice_027 ?_
    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 259).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true
    refine all_of_verified_slice firstFarther_suffix_slice_028 ?_
    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 270).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true
    refine all_of_verified_slice firstFarther_suffix_slice_029 ?_
    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 282).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true
    refine all_of_verified_slice firstFarther_suffix_slice_030 ?_
    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 302).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true
    decide +kernel
  exact List.all_eq_true.mp hAll row hRow

#print axioms eighth_suffix_check_firstFarther

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
