import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_3_numeric_00234_457 : nearPrefixAtSecondCheck457 57541523968855453 40509232342592651263 70243201813508792023 527497616439822516223 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00235_457 : nearPrefixAtSecondCheck457 57541523968855453 40509232342592651263 70243201813508792023 574669824898593973831 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00236_457 : nearPrefixAtSecondCheck457 57541523968855453 40509232342592651263 70243201813508792023 648147725985517666303 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00237_457 : nearPrefixAtSecondCheck457 57541523968855453 40509232342592651263 70243201813508792023 891203123142730227457 = true := by
  decide +kernel

#print axioms near_prefix_3_numeric_00234_457
#print axioms near_prefix_3_numeric_00235_457
#print axioms near_prefix_3_numeric_00236_457
#print axioms near_prefix_3_numeric_00237_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
