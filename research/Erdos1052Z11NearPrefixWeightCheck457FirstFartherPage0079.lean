import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_numeric_00428_457 : nearPrefixHeadCheck457 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 648147725985517666303 4633559988187553595391 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00429_457 : nearPrefixAtThirdCheck457 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 842465452428012702013 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00430_457 : nearPrefixAtThirdCheck457 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00431_457 : nearPrefixAtThirdCheck457 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 935394667426513682431 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00432_457 : nearPrefixAtThirdCheck457 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 942757631008264484863 = true := by
  decide +kernel

#print axioms near_prefix_1_numeric_00428_457
#print axioms near_prefix_1_numeric_00429_457
#print axioms near_prefix_1_numeric_00430_457
#print axioms near_prefix_1_numeric_00431_457
#print axioms near_prefix_1_numeric_00432_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
