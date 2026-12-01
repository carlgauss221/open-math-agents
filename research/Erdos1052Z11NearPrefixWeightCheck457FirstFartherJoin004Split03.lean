import Erdos1052Z11NearPrefixWeightTraversal457
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherJoin004Split02
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0069
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0070
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0071
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0072
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0073

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_join_00023_457 : nearPrefixAtThirdCheck457 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 = [1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151, 9803234355525965987071, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_join_00022_457,
      near_prefix_1_numeric_00393_457,
      near_prefix_1_numeric_00394_457,
      near_prefix_1_numeric_00395_457,
      near_prefix_1_numeric_00396_457,
      near_prefix_1_numeric_00397_457,
      near_prefix_1_numeric_00398_457,
      near_prefix_1_numeric_00399_457,
      near_prefix_1_numeric_00400_457,
      near_prefix_1_numeric_00401_457,
      near_prefix_1_numeric_00402_457,
      near_prefix_1_numeric_00403_457,
      near_prefix_1_numeric_00404_457,
      near_prefix_1_numeric_00405_457,
      near_prefix_1_numeric_00406_457,
      near_prefix_1_numeric_00407_457,
      near_prefix_1_numeric_00408_457, trivial⟩

#print axioms near_prefix_1_join_00023_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
