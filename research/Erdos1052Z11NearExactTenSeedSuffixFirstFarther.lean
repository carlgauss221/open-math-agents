import Erdos1052Z11NearExactTenSeedSuffixFirstFarther000
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther001
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther002
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther003
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther004
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther005
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther006
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther007
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther008
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther009
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther010
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther011
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther012
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther013
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther014
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther015
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther016
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther017
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther018
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther019
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther020
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther021
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther022
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther023
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther024
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther025
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther026
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther027
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther028
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther029
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther030
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther031
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther032
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther033
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther034
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther035
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther036
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther037
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther038
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther039
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther040
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther041
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther042
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther043
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther044
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther045
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther046
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther047
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther048
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther049
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther050
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther051
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther052
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther053
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther054
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther055
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther056
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther057
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther058
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther059

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

theorem seed_suffix_check_firstFarther (row : SeedHeadRow)
    (hRow : row ∈ seedHeadRows 57541523965341613 40509232342592651263) :
    fullHeadCheck 57541523965341613 40509232342592651263 row = true := by
  have hAll : (seedHeadRows 57541523965341613 40509232342592651263).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 0).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_000 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 4).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_001 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 7).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_002 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 16).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_003 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 18).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_004 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 20).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_005 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 22).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_006 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 28).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_007 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 30).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_008 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 37).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_009 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 45).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_010 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 54).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_011 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 65).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_012 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 70).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_013 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 75).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_014 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 77).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_015 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 80).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_016 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 85).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_017 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 87).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_018 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 88).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_019 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 90).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_020 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 92).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_021 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 98).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_022 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 100).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_023 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 103).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_024 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 110).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_025 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 114).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_026 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 120).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_027 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 122).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_028 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 130).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_029 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 145).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_030 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 151).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_031 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 158).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_032 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 161).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_033 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 170).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_034 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 172).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_035 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 174).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_036 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 175).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_037 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 177).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_038 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 180).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_039 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 185).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_040 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 186).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_041 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 188).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_042 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 194).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_043 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 202).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_044 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 214).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_045 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 215).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_046 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 220).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_047 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 226).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_048 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 230).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_049 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 238).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_050 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 254).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_051 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 255).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_052 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 257).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_053 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 259).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_054 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 265).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_055 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 271).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_056 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 281).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_057 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 286).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_058 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 300).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    refine all_of_verified_slice firstFarther_suffix_slice_059 ?_

    change ((seedHeadRows 57541523965341613 40509232342592651263).drop 302).all (fullHeadCheck 57541523965341613 40509232342592651263) = true

    decide +kernel
  exact List.all_eq_true.mp hAll row hRow

#print axioms seed_suffix_check_firstFarther

end OMA.Erdos1052Z11NearExactTenSeedTraversal
