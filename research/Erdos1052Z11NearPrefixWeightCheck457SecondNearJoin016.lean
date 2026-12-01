import Erdos1052Z11NearPrefixWeightCheck457SecondNearJoin014
import Erdos1052Z11NearPrefixWeightCheck457SecondNearJoin015
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0223
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0224
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0225
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0226
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0227
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0228
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0229
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0230
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0231
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0232
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0233

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_join_00080_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 = [527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_01261_457,
      near_prefix_2_numeric_01262_457,
      near_prefix_2_numeric_01263_457,
      near_prefix_2_numeric_01264_457,
      near_prefix_2_numeric_01265_457,
      near_prefix_2_numeric_01266_457,
      near_prefix_2_numeric_01267_457,
      near_prefix_2_numeric_01268_457,
      near_prefix_2_numeric_01269_457,
      near_prefix_2_numeric_01270_457,
      near_prefix_2_numeric_01271_457, trivial⟩

theorem near_prefix_2_join_00081_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 314422407899058274303 527497616439822516223 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 314422407899058274303 527497616439822516223 = [574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_01272_457,
      near_prefix_2_numeric_01273_457,
      near_prefix_2_numeric_01274_457,
      near_prefix_2_numeric_01275_457,
      near_prefix_2_numeric_01276_457,
      near_prefix_2_numeric_01277_457,
      near_prefix_2_numeric_01278_457,
      near_prefix_2_numeric_01279_457,
      near_prefix_2_numeric_01280_457,
      near_prefix_2_numeric_01281_457,
      near_prefix_2_numeric_01282_457, trivial⟩

theorem near_prefix_2_join_00082_457 : nearPrefixAtFirstCheck457 57541523968855453 25364273089539473407 314422407899058274303 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523968855453 25364273089539473407 314422407899058274303 = [342821937246779184127, 383634630657928331263, 421232720687428272127, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_join_00072_457,
      near_prefix_2_join_00078_457,
      near_prefix_2_join_00079_457,
      near_prefix_2_join_00080_457,
      near_prefix_2_join_00081_457,
      near_prefix_2_numeric_01283_457,
      near_prefix_2_numeric_01284_457,
      near_prefix_2_numeric_01285_457,
      near_prefix_2_numeric_01286_457,
      near_prefix_2_numeric_01287_457,
      near_prefix_2_numeric_01288_457,
      near_prefix_2_numeric_01289_457,
      near_prefix_2_numeric_01290_457,
      near_prefix_2_numeric_01291_457,
      near_prefix_2_numeric_01292_457, trivial⟩

theorem near_prefix_2_join_00083_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 = [891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_01293_457,
      near_prefix_2_numeric_01294_457,
      near_prefix_2_numeric_01295_457,
      near_prefix_2_numeric_01296_457,
      near_prefix_2_numeric_01297_457,
      near_prefix_2_numeric_01298_457,
      near_prefix_2_numeric_01299_457,
      near_prefix_2_numeric_01300_457,
      near_prefix_2_numeric_01301_457,
      near_prefix_2_numeric_01302_457,
      near_prefix_2_numeric_01303_457,
      near_prefix_2_numeric_01304_457,
      near_prefix_2_numeric_01305_457,
      near_prefix_2_numeric_01306_457, trivial⟩

theorem near_prefix_2_join_00084_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 = [574669824898593973831, 648147725985517666303, 891203123142730227457, 935394667426513682431, 942757631008264484863, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_01307_457,
      near_prefix_2_numeric_01308_457,
      near_prefix_2_numeric_01309_457,
      near_prefix_2_numeric_01310_457,
      near_prefix_2_numeric_01311_457,
      near_prefix_2_numeric_01312_457,
      near_prefix_2_numeric_01313_457,
      near_prefix_2_numeric_01314_457,
      near_prefix_2_numeric_01315_457,
      near_prefix_2_numeric_01316_457,
      near_prefix_2_numeric_01317_457,
      near_prefix_2_numeric_01318_457,
      near_prefix_2_numeric_01319_457,
      near_prefix_2_numeric_01320_457,
      near_prefix_2_numeric_01321_457, trivial⟩

#print axioms near_prefix_2_join_00084_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
