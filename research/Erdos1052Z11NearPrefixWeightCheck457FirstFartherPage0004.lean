import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_numeric_00023_457 : nearPrefixHeadCheck457 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1684930904856882839551 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00024_457 : nearPrefixHeadCheck457 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1729323243444820508671 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00025_457 : nearPrefixHeadCheck457 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1994594657339799240703 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00026_457 : nearPrefixHeadCheck457 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 2450808588881491496767 = true := by
  decide +kernel

#print axioms near_prefix_1_numeric_00023_457
#print axioms near_prefix_1_numeric_00024_457
#print axioms near_prefix_1_numeric_00025_457
#print axioms near_prefix_1_numeric_00026_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
