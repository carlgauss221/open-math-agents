import Erdos1052Z11NearPrefixWeightTraversal457
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0058
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0059

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_join_00020_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 = [487300670404803166207, 498650091216252698623, 527497616439822516223, 648147725985517666303, 842465452428012702013, 921302829984080986111, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2450808588881491496767, 3011361496229313396223, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00295_457,
      near_prefix_1_numeric_00296_457,
      near_prefix_1_numeric_00297_457,
      near_prefix_1_numeric_00298_457,
      near_prefix_1_numeric_00299_457,
      near_prefix_1_numeric_00300_457,
      near_prefix_1_numeric_00301_457,
      near_prefix_1_numeric_00302_457,
      near_prefix_1_numeric_00303_457,
      near_prefix_1_numeric_00304_457,
      near_prefix_1_numeric_00305_457,
      near_prefix_1_numeric_00306_457,
      near_prefix_1_numeric_00307_457,
      near_prefix_1_numeric_00308_457,
      near_prefix_1_numeric_00309_457,
      near_prefix_1_numeric_00310_457, trivial⟩

#print axioms near_prefix_1_join_00020_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
