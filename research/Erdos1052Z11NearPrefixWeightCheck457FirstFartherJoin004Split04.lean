import Erdos1052Z11NearPrefixWeightTraversal457
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0077
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0078
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0079

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_join_00024_457 : nearPrefixAtThirdCheck457 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 648147725985517666303 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 648147725985517666303 = [842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00413_457,
      near_prefix_1_numeric_00414_457,
      near_prefix_1_numeric_00415_457,
      near_prefix_1_numeric_00416_457,
      near_prefix_1_numeric_00417_457,
      near_prefix_1_numeric_00418_457,
      near_prefix_1_numeric_00419_457,
      near_prefix_1_numeric_00420_457,
      near_prefix_1_numeric_00421_457,
      near_prefix_1_numeric_00422_457,
      near_prefix_1_numeric_00423_457,
      near_prefix_1_numeric_00424_457,
      near_prefix_1_numeric_00425_457,
      near_prefix_1_numeric_00426_457,
      near_prefix_1_numeric_00427_457,
      near_prefix_1_numeric_00428_457, trivial⟩

#print axioms near_prefix_1_join_00024_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
