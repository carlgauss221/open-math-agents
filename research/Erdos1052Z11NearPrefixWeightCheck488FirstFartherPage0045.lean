import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_numeric_00277_488 : nearPrefixHeadCheck488 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 1371287748987116736511 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00278_488 : nearPrefixHeadCheck488 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 1534538522631621049663 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00279_488 : nearPrefixHeadCheck488 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 1545350439897193424527 = true := by
  decide +kernel

#print axioms near_prefix_1_numeric_00277_488
#print axioms near_prefix_1_numeric_00278_488
#print axioms near_prefix_1_numeric_00279_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
