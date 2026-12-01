import Erdos1052Z11NearPrefixWeightCheck457SecondNearJoin012
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0174
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0175
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0178
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0179
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0180
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0181
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0182
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0183
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0184
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0185
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0186
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0187
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0188
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0189
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0190
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0191

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_join_00065_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 = [527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_01026_457,
      near_prefix_2_numeric_01027_457,
      near_prefix_2_join_00064_457,
      near_prefix_2_numeric_01042_457,
      near_prefix_2_numeric_01043_457,
      near_prefix_2_numeric_01044_457,
      near_prefix_2_numeric_01045_457,
      near_prefix_2_numeric_01046_457,
      near_prefix_2_numeric_01047_457,
      near_prefix_2_numeric_01048_457,
      near_prefix_2_numeric_01049_457,
      near_prefix_2_numeric_01050_457,
      near_prefix_2_numeric_01051_457,
      near_prefix_2_numeric_01052_457,
      near_prefix_2_numeric_01053_457, trivial⟩

theorem near_prefix_2_join_00066_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 648147725985517666303 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 648147725985517666303 = [891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_01055_457,
      near_prefix_2_numeric_01056_457,
      near_prefix_2_numeric_01057_457,
      near_prefix_2_numeric_01058_457,
      near_prefix_2_numeric_01059_457,
      near_prefix_2_numeric_01060_457,
      near_prefix_2_numeric_01061_457,
      near_prefix_2_numeric_01062_457,
      near_prefix_2_numeric_01063_457,
      near_prefix_2_numeric_01064_457,
      near_prefix_2_numeric_01065_457,
      near_prefix_2_numeric_01066_457,
      near_prefix_2_numeric_01067_457,
      near_prefix_2_numeric_01068_457,
      near_prefix_2_numeric_01069_457,
      near_prefix_2_numeric_01070_457, trivial⟩

theorem near_prefix_2_join_00067_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 = [574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_01054_457,
      near_prefix_2_join_00066_457,
      near_prefix_2_numeric_01071_457,
      near_prefix_2_numeric_01072_457,
      near_prefix_2_numeric_01073_457,
      near_prefix_2_numeric_01074_457,
      near_prefix_2_numeric_01075_457,
      near_prefix_2_numeric_01076_457,
      near_prefix_2_numeric_01077_457,
      near_prefix_2_numeric_01078_457,
      near_prefix_2_numeric_01079_457,
      near_prefix_2_numeric_01080_457,
      near_prefix_2_numeric_01081_457,
      near_prefix_2_numeric_01082_457,
      near_prefix_2_numeric_01083_457, trivial⟩

theorem near_prefix_2_join_00068_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 = [648147725985517666303, 921302829984080986111, 942757631008264484863, 1149339649797187947661, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_01084_457,
      near_prefix_2_numeric_01085_457,
      near_prefix_2_numeric_01086_457,
      near_prefix_2_numeric_01087_457,
      near_prefix_2_numeric_01088_457,
      near_prefix_2_numeric_01089_457,
      near_prefix_2_numeric_01090_457,
      near_prefix_2_numeric_01091_457,
      near_prefix_2_numeric_01092_457,
      near_prefix_2_numeric_01093_457,
      near_prefix_2_numeric_01094_457,
      near_prefix_2_numeric_01095_457, trivial⟩

theorem near_prefix_2_join_00069_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 222800780807521697791 648147725985517666303 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 222800780807521697791 648147725985517666303 = [891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_01096_457,
      near_prefix_2_numeric_01097_457,
      near_prefix_2_numeric_01098_457,
      near_prefix_2_numeric_01099_457,
      near_prefix_2_numeric_01100_457,
      near_prefix_2_numeric_01101_457,
      near_prefix_2_numeric_01102_457,
      near_prefix_2_numeric_01103_457,
      near_prefix_2_numeric_01104_457,
      near_prefix_2_numeric_01105_457,
      near_prefix_2_numeric_01106_457,
      near_prefix_2_numeric_01107_457,
      near_prefix_2_numeric_01108_457,
      near_prefix_2_numeric_01109_457, trivial⟩

#print axioms near_prefix_2_join_00069_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
