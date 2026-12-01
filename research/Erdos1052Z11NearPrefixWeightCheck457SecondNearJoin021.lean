import Erdos1052Z11NearPrefixWeightCheck457SecondNearJoin004
import Erdos1052Z11NearPrefixWeightCheck457SecondNearJoin007
import Erdos1052Z11NearPrefixWeightCheck457SecondNearJoin014
import Erdos1052Z11NearPrefixWeightCheck457SecondNearJoin016
import Erdos1052Z11NearPrefixWeightCheck457SecondNearJoin017
import Erdos1052Z11NearPrefixWeightCheck457SecondNearJoin019
import Erdos1052Z11NearPrefixWeightCheck457SecondNearJoin020
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0282
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0283
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0284

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_join_00105_457 : nearPrefixAtFirstCheck457 57541523968855453 25364273089539473407 648147725985517666303 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523968855453 25364273089539473407 648147725985517666303 = [891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_01557_457,
      near_prefix_2_numeric_01558_457,
      near_prefix_2_numeric_01559_457,
      near_prefix_2_numeric_01560_457,
      near_prefix_2_numeric_01561_457,
      near_prefix_2_numeric_01562_457, trivial⟩

theorem near_prefix_2_join_00106_457 : nearPrefixProfileCheck457 57541523968855453 25364273089539473407  = true := by
  unfold nearPrefixProfileCheck457
  have hChoices : nearPrefixFirstChoices488 57541523968855453 25364273089539473407  = [117845041088275939327, 177917354031751407391, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 421232720687428272127, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_join_00022_457,
      near_prefix_2_join_00037_457,
      near_prefix_2_join_00070_457,
      near_prefix_2_join_00082_457,
      near_prefix_2_join_00088_457,
      near_prefix_2_join_00098_457,
      near_prefix_2_join_00101_457,
      near_prefix_2_join_00102_457,
      near_prefix_2_join_00103_457,
      near_prefix_2_join_00104_457,
      near_prefix_2_join_00105_457,
      near_prefix_2_numeric_01563_457,
      near_prefix_2_numeric_01564_457,
      near_prefix_2_numeric_01565_457,
      near_prefix_2_numeric_01566_457,
      near_prefix_2_numeric_01567_457,
      near_prefix_2_numeric_01568_457, trivial⟩

#print axioms near_prefix_2_join_00106_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
