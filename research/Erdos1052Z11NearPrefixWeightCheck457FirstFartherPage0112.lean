import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_numeric_00606_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 104485412229994807747 527497616439822516223 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00607_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 104485412229994807747 648147725985517666303 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00608_457 : nearPrefixAtThirdCheck457 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 = true := by
  decide +kernel

#print axioms near_prefix_1_numeric_00606_457
#print axioms near_prefix_1_numeric_00607_457
#print axioms near_prefix_1_numeric_00608_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
