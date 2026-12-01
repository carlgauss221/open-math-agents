import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_numeric_00027_457 : nearPrefixHeadCheck457 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 2721148123422585257983 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00028_457 : nearPrefixHeadCheck457 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 3011361496229313396223 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00029_457 : nearPrefixHeadCheck457 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 4633559988187553595391 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00030_457 : nearPrefixHeadCheck457 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 8439961874473915773151 = true := by
  decide +kernel

#print axioms near_prefix_1_numeric_00027_457
#print axioms near_prefix_1_numeric_00028_457
#print axioms near_prefix_1_numeric_00029_457
#print axioms near_prefix_1_numeric_00030_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
