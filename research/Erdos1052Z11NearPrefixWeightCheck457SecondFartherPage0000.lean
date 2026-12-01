import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_3_numeric_00000_457 : nearPrefixAtThirdCheck457 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 487300670404803166207 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00001_457 : nearPrefixAtThirdCheck457 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 527497616439822516223 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00002_457 : nearPrefixAtThirdCheck457 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 574669824898593973831 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00003_457 : nearPrefixAtThirdCheck457 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 648147725985517666303 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00004_457 : nearPrefixAtThirdCheck457 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 891203123142730227457 = true := by
  decide +kernel

#print axioms near_prefix_3_numeric_00000_457
#print axioms near_prefix_3_numeric_00001_457
#print axioms near_prefix_3_numeric_00002_457
#print axioms near_prefix_3_numeric_00003_457
#print axioms near_prefix_3_numeric_00004_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
