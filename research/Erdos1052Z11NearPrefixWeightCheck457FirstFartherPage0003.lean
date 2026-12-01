import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_numeric_00019_457 : nearPrefixAtThirdCheck457 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 342821937246779184127 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00020_457 : nearPrefixHeadCheck457 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1371287748987116736511 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00021_457 : nearPrefixHeadCheck457 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1534538522631621049663 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00022_457 : nearPrefixHeadCheck457 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1545350439897193424527 = true := by
  decide +kernel

#print axioms near_prefix_1_numeric_00019_457
#print axioms near_prefix_1_numeric_00020_457
#print axioms near_prefix_1_numeric_00021_457
#print axioms near_prefix_1_numeric_00022_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
