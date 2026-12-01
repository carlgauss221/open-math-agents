import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_numeric_00696_457 : nearPrefixAtThirdCheck457 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 202913604079687311403 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00697_457 : nearPrefixHeadCheck457 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 222800780807521697791 314422407899058274303 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00698_457 : nearPrefixHeadCheck457 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 222800780807521697791 342821937246779184127 = true := by
  decide +kernel

#print axioms near_prefix_1_numeric_00696_457
#print axioms near_prefix_1_numeric_00697_457
#print axioms near_prefix_1_numeric_00698_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
