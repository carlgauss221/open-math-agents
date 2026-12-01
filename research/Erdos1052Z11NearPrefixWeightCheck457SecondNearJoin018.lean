import Erdos1052Z11NearPrefixWeightCheck457SecondNearJoin017
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0247
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0248
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0249
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0250
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0251
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0252
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0253
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0254
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0255
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0256
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0257
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0258

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_join_00090_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 = [574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_01387_457,
      near_prefix_2_numeric_01388_457,
      near_prefix_2_numeric_01389_457,
      near_prefix_2_numeric_01390_457,
      near_prefix_2_numeric_01391_457,
      near_prefix_2_numeric_01392_457,
      near_prefix_2_numeric_01393_457,
      near_prefix_2_numeric_01394_457,
      near_prefix_2_numeric_01395_457,
      near_prefix_2_numeric_01396_457,
      near_prefix_2_numeric_01397_457,
      near_prefix_2_numeric_01398_457,
      near_prefix_2_numeric_01399_457,
      near_prefix_2_numeric_01400_457, trivial⟩

theorem near_prefix_2_join_00091_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 648147725985517666303 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 648147725985517666303 = [891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_01402_457,
      near_prefix_2_numeric_01403_457,
      near_prefix_2_numeric_01404_457,
      near_prefix_2_numeric_01405_457,
      near_prefix_2_numeric_01406_457,
      near_prefix_2_numeric_01407_457,
      near_prefix_2_numeric_01408_457,
      near_prefix_2_numeric_01409_457,
      near_prefix_2_numeric_01410_457,
      near_prefix_2_numeric_01411_457,
      near_prefix_2_numeric_01412_457,
      near_prefix_2_numeric_01413_457,
      near_prefix_2_numeric_01414_457, trivial⟩

theorem near_prefix_2_join_00092_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 = [487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_join_00089_457,
      near_prefix_2_join_00090_457,
      near_prefix_2_numeric_01401_457,
      near_prefix_2_join_00091_457,
      near_prefix_2_numeric_01415_457,
      near_prefix_2_numeric_01416_457,
      near_prefix_2_numeric_01417_457,
      near_prefix_2_numeric_01418_457,
      near_prefix_2_numeric_01419_457,
      near_prefix_2_numeric_01420_457,
      near_prefix_2_numeric_01421_457,
      near_prefix_2_numeric_01422_457,
      near_prefix_2_numeric_01423_457,
      near_prefix_2_numeric_01424_457,
      near_prefix_2_numeric_01425_457, trivial⟩

theorem near_prefix_2_join_00093_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 = [574669824898593973831, 648147725985517666303, 891203123142730227457, 935394667426513682431, 942757631008264484863, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_01426_457,
      near_prefix_2_numeric_01427_457,
      near_prefix_2_numeric_01428_457,
      near_prefix_2_numeric_01429_457,
      near_prefix_2_numeric_01430_457,
      near_prefix_2_numeric_01431_457,
      near_prefix_2_numeric_01432_457,
      near_prefix_2_numeric_01433_457,
      near_prefix_2_numeric_01434_457,
      near_prefix_2_numeric_01435_457,
      near_prefix_2_numeric_01436_457,
      near_prefix_2_numeric_01437_457,
      near_prefix_2_numeric_01438_457, trivial⟩

theorem near_prefix_2_join_00094_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 = [527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_join_00093_457,
      near_prefix_2_numeric_01439_457,
      near_prefix_2_numeric_01440_457,
      near_prefix_2_numeric_01441_457,
      near_prefix_2_numeric_01442_457,
      near_prefix_2_numeric_01443_457,
      near_prefix_2_numeric_01444_457,
      near_prefix_2_numeric_01445_457,
      near_prefix_2_numeric_01446_457,
      near_prefix_2_numeric_01447_457,
      near_prefix_2_numeric_01448_457,
      near_prefix_2_numeric_01449_457,
      near_prefix_2_numeric_01450_457, trivial⟩

#print axioms near_prefix_2_join_00094_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
