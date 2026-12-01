import Erdos1052Z11NearPrefixWeightTraversal457
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0044
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0045

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_3_join_00018_457 : nearPrefixAtSecondCheck457 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 = [487300670404803166207, 527497616439822516223, 648147725985517666303, 891203123142730227457, 921302829984080986111, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 3011361496229313396223, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00242_457,
      near_prefix_3_numeric_00243_457,
      near_prefix_3_numeric_00244_457,
      near_prefix_3_numeric_00245_457,
      near_prefix_3_numeric_00246_457,
      near_prefix_3_numeric_00247_457,
      near_prefix_3_numeric_00248_457,
      near_prefix_3_numeric_00249_457,
      near_prefix_3_numeric_00250_457,
      near_prefix_3_numeric_00251_457,
      near_prefix_3_numeric_00252_457,
      near_prefix_3_numeric_00253_457,
      near_prefix_3_numeric_00254_457,
      near_prefix_3_numeric_00255_457, trivial⟩

#print axioms near_prefix_3_join_00018_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
