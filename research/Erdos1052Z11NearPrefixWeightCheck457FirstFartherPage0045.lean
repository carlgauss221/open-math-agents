import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_numeric_00230_457 : nearPrefixHeadCheck457 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 527497616439822516223 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00231_457 : nearPrefixHeadCheck457 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 574669824898593973831 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00232_457 : nearPrefixHeadCheck457 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 648147725985517666303 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00233_457 : nearPrefixHeadCheck457 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 842465452428012702013 = true := by
  decide +kernel

#print axioms near_prefix_1_numeric_00230_457
#print axioms near_prefix_1_numeric_00231_457
#print axioms near_prefix_1_numeric_00232_457
#print axioms near_prefix_1_numeric_00233_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
