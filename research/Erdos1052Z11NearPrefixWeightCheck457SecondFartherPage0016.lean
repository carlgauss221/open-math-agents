import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_3_numeric_00099_457 : nearPrefixAtThirdCheck457 57541523968855453 40509232342592651263 62331255119565671263 383634630657928331263 648147725985517666303 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00100_457 : nearPrefixAtThirdCheck457 57541523968855453 40509232342592651263 62331255119565671263 383634630657928331263 891203123142730227457 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00101_457 : nearPrefixAtThirdCheck457 57541523968855453 40509232342592651263 62331255119565671263 383634630657928331263 921302829984080986111 = true := by
  decide +kernel

#print axioms near_prefix_3_numeric_00099_457
#print axioms near_prefix_3_numeric_00100_457
#print axioms near_prefix_3_numeric_00101_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
