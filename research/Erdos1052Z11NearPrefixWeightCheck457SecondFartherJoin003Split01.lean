import Erdos1052Z11NearPrefixWeightTraversal457
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0040
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0041
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0042

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_3_join_00016_457 : nearPrefixAtSecondCheck457 57541523968855453 40509232342592651263 70243201813508792023 383634630657928331263 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 40509232342592651263 70243201813508792023 383634630657928331263 = [487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1360574061077725959937, 1371287748987116736511] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00222_457,
      near_prefix_3_numeric_00223_457,
      near_prefix_3_numeric_00224_457,
      near_prefix_3_numeric_00225_457,
      near_prefix_3_numeric_00226_457,
      near_prefix_3_numeric_00227_457,
      near_prefix_3_numeric_00228_457,
      near_prefix_3_numeric_00229_457,
      near_prefix_3_numeric_00230_457,
      near_prefix_3_numeric_00231_457,
      near_prefix_3_numeric_00232_457, trivial⟩

#print axioms near_prefix_3_join_00016_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
