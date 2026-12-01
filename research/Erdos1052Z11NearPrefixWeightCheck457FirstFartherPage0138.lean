import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_numeric_00765_457 : nearPrefixHeadCheck457 57541523965341613 40509232342592651263 117845041088275939327 222800780807521697791 314422407899058274303 1197513616878056488663 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00766_457 : nearPrefixAtThirdCheck457 57541523965341613 40509232342592651263 117845041088275939327 222800780807521697791 342821937246779184127 = true := by
  decide +kernel

#print axioms near_prefix_1_numeric_00765_457
#print axioms near_prefix_1_numeric_00766_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
