import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_numeric_00397_457 : nearPrefixHeadCheck457 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 1994594657339799240703 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00398_457 : nearPrefixHeadCheck457 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 2450808588881491496767 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00399_457 : nearPrefixHeadCheck457 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 2721148123422585257983 = true := by
  decide +kernel

#print axioms near_prefix_1_numeric_00397_457
#print axioms near_prefix_1_numeric_00398_457
#print axioms near_prefix_1_numeric_00399_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
