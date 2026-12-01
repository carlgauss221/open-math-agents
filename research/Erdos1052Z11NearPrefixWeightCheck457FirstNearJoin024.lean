import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin023
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0336
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0338
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0339
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0340
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0341
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0342
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0343
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0344
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0345
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0346
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0347
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0348
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0349

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_join_00120_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 = [487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2450808588881491496767] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00116_457,
      near_prefix_0_join_00117_457,
      near_prefix_0_join_00118_457,
      near_prefix_0_numeric_02021_457,
      near_prefix_0_join_00119_457,
      near_prefix_0_numeric_02036_457,
      near_prefix_0_numeric_02037_457,
      near_prefix_0_numeric_02038_457,
      near_prefix_0_numeric_02039_457,
      near_prefix_0_numeric_02040_457,
      near_prefix_0_numeric_02041_457,
      near_prefix_0_numeric_02042_457,
      near_prefix_0_numeric_02043_457,
      near_prefix_0_numeric_02044_457,
      near_prefix_0_numeric_02045_457,
      near_prefix_0_numeric_02046_457,
      near_prefix_0_numeric_02047_457, trivial⟩

theorem near_prefix_0_join_00121_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 498650091216252698623 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 498650091216252698623 = [527497616439822516223, 574669824898593973831, 648147725985517666303, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_02048_457,
      near_prefix_0_numeric_02049_457,
      near_prefix_0_numeric_02050_457,
      near_prefix_0_numeric_02051_457,
      near_prefix_0_numeric_02052_457,
      near_prefix_0_numeric_02053_457,
      near_prefix_0_numeric_02054_457,
      near_prefix_0_numeric_02055_457,
      near_prefix_0_numeric_02056_457,
      near_prefix_0_numeric_02057_457,
      near_prefix_0_numeric_02058_457,
      near_prefix_0_numeric_02059_457,
      near_prefix_0_numeric_02060_457,
      near_prefix_0_numeric_02061_457, trivial⟩

theorem near_prefix_0_join_00122_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 = [574669824898593973831, 648147725985517666303, 842465452428012702013, 935394667426513682431, 942757631008264484863, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_02062_457,
      near_prefix_0_numeric_02063_457,
      near_prefix_0_numeric_02064_457,
      near_prefix_0_numeric_02065_457,
      near_prefix_0_numeric_02066_457,
      near_prefix_0_numeric_02067_457,
      near_prefix_0_numeric_02068_457,
      near_prefix_0_numeric_02069_457,
      near_prefix_0_numeric_02070_457,
      near_prefix_0_numeric_02071_457,
      near_prefix_0_numeric_02072_457,
      near_prefix_0_numeric_02073_457,
      near_prefix_0_numeric_02074_457,
      near_prefix_0_numeric_02075_457, trivial⟩

theorem near_prefix_0_join_00123_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 = [498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00121_457,
      near_prefix_0_join_00122_457,
      near_prefix_0_numeric_02076_457,
      near_prefix_0_numeric_02077_457,
      near_prefix_0_numeric_02078_457,
      near_prefix_0_numeric_02079_457,
      near_prefix_0_numeric_02080_457,
      near_prefix_0_numeric_02081_457,
      near_prefix_0_numeric_02082_457,
      near_prefix_0_numeric_02083_457,
      near_prefix_0_numeric_02084_457,
      near_prefix_0_numeric_02085_457,
      near_prefix_0_numeric_02086_457,
      near_prefix_0_numeric_02087_457, trivial⟩

theorem near_prefix_0_join_00124_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 527497616439822516223 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 527497616439822516223 = [574669824898593973831, 648147725985517666303, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_02088_457,
      near_prefix_0_numeric_02089_457,
      near_prefix_0_numeric_02090_457,
      near_prefix_0_numeric_02091_457,
      near_prefix_0_numeric_02092_457,
      near_prefix_0_numeric_02093_457,
      near_prefix_0_numeric_02094_457,
      near_prefix_0_numeric_02095_457,
      near_prefix_0_numeric_02096_457,
      near_prefix_0_numeric_02097_457,
      near_prefix_0_numeric_02098_457,
      near_prefix_0_numeric_02099_457,
      near_prefix_0_numeric_02100_457,
      near_prefix_0_numeric_02101_457, trivial⟩

#print axioms near_prefix_0_join_00124_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
