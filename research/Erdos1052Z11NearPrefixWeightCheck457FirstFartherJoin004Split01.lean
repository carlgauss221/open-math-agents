import Erdos1052Z11NearPrefixWeightTraversal457
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0060
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0061
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0062

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_join_00021_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 = [383634630657928331263, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00311_457,
      near_prefix_1_numeric_00312_457,
      near_prefix_1_numeric_00313_457,
      near_prefix_1_numeric_00314_457,
      near_prefix_1_numeric_00315_457,
      near_prefix_1_numeric_00316_457,
      near_prefix_1_numeric_00317_457,
      near_prefix_1_numeric_00318_457,
      near_prefix_1_numeric_00319_457,
      near_prefix_1_numeric_00320_457,
      near_prefix_1_numeric_00321_457,
      near_prefix_1_numeric_00322_457,
      near_prefix_1_numeric_00323_457,
      near_prefix_1_numeric_00324_457,
      near_prefix_1_numeric_00325_457,
      near_prefix_1_numeric_00326_457,
      near_prefix_1_numeric_00327_457, trivial⟩

#print axioms near_prefix_1_join_00021_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
