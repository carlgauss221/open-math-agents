import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_3_numeric_00423_457 : nearPrefixAtSecondCheck457 57541523968855453 40509232342592651263 81018465710462545231 342821937246779184127 = true := by
  decide +kernel

#print axioms near_prefix_3_numeric_00423_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
