import Erdos1052Z11NearPrefixWeightCheck457SecondNearJoin005
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0059
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0068
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0069
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0070
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0071
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0075
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0076
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0077
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0078
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0079
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0080
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0081
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0082
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0083
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0084
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0085
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0086
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0087
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0088
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0089

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_join_00030_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 = [891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00357_457,
      near_prefix_2_join_00026_457,
      near_prefix_2_join_00027_457,
      near_prefix_2_join_00028_457,
      near_prefix_2_numeric_00399_457,
      near_prefix_2_numeric_00400_457,
      near_prefix_2_numeric_00401_457,
      near_prefix_2_numeric_00402_457,
      near_prefix_2_join_00029_457,
      near_prefix_2_numeric_00416_457,
      near_prefix_2_numeric_00417_457,
      near_prefix_2_numeric_00418_457,
      near_prefix_2_numeric_00419_457,
      near_prefix_2_numeric_00420_457,
      near_prefix_2_numeric_00421_457,
      near_prefix_2_numeric_00422_457,
      near_prefix_2_numeric_00423_457,
      near_prefix_2_numeric_00424_457, trivial⟩

theorem near_prefix_2_join_00031_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 = [891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00425_457,
      near_prefix_2_numeric_00426_457,
      near_prefix_2_numeric_00427_457,
      near_prefix_2_numeric_00428_457,
      near_prefix_2_numeric_00429_457,
      near_prefix_2_numeric_00430_457,
      near_prefix_2_numeric_00431_457,
      near_prefix_2_numeric_00432_457,
      near_prefix_2_numeric_00433_457,
      near_prefix_2_numeric_00434_457,
      near_prefix_2_numeric_00435_457,
      near_prefix_2_numeric_00436_457,
      near_prefix_2_numeric_00437_457,
      near_prefix_2_numeric_00438_457,
      near_prefix_2_numeric_00439_457,
      near_prefix_2_numeric_00440_457, trivial⟩

theorem near_prefix_2_join_00032_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 = [574669824898593973831, 648147725985517666303, 891203123142730227457, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00441_457,
      near_prefix_2_numeric_00442_457,
      near_prefix_2_numeric_00443_457,
      near_prefix_2_numeric_00444_457,
      near_prefix_2_numeric_00445_457,
      near_prefix_2_numeric_00446_457,
      near_prefix_2_numeric_00447_457,
      near_prefix_2_numeric_00448_457,
      near_prefix_2_numeric_00449_457,
      near_prefix_2_numeric_00450_457,
      near_prefix_2_numeric_00451_457,
      near_prefix_2_numeric_00452_457,
      near_prefix_2_numeric_00453_457,
      near_prefix_2_numeric_00454_457,
      near_prefix_2_numeric_00455_457,
      near_prefix_2_numeric_00456_457, trivial⟩

theorem near_prefix_2_join_00033_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 648147725985517666303 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 648147725985517666303 = [2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151, 9803234355530954362111, 10953302443211727306751, 10970302006087645134847, 17383762203182467708417, 18505519322966204489971] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00458_457,
      near_prefix_2_numeric_00459_457,
      near_prefix_2_numeric_00460_457,
      near_prefix_2_numeric_00461_457,
      near_prefix_2_numeric_00462_457,
      near_prefix_2_numeric_00463_457,
      near_prefix_2_numeric_00464_457,
      near_prefix_2_numeric_00465_457,
      near_prefix_2_numeric_00466_457,
      near_prefix_2_numeric_00467_457,
      near_prefix_2_numeric_00468_457, trivial⟩

theorem near_prefix_2_join_00034_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 = [574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00457_457,
      near_prefix_2_join_00033_457,
      near_prefix_2_numeric_00469_457,
      near_prefix_2_numeric_00470_457,
      near_prefix_2_numeric_00471_457,
      near_prefix_2_numeric_00472_457,
      near_prefix_2_numeric_00473_457,
      near_prefix_2_numeric_00474_457,
      near_prefix_2_numeric_00475_457,
      near_prefix_2_numeric_00476_457,
      near_prefix_2_numeric_00477_457,
      near_prefix_2_numeric_00478_457,
      near_prefix_2_numeric_00479_457,
      near_prefix_2_numeric_00480_457,
      near_prefix_2_numeric_00481_457,
      near_prefix_2_numeric_00482_457,
      near_prefix_2_numeric_00483_457, trivial⟩

#print axioms near_prefix_2_join_00034_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
