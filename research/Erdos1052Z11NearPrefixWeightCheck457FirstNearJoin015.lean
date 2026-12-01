import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin012
import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin013
import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin014
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0217
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0218
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0219
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0220
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0221
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0222
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0223
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0224
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0225
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0226
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0227
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0228
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0229
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0230
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0231
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0232

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_join_00075_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 = [487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00060_457,
      near_prefix_0_join_00061_457,
      near_prefix_0_join_00064_457,
      near_prefix_0_join_00067_457,
      near_prefix_0_join_00070_457,
      near_prefix_0_join_00071_457,
      near_prefix_0_join_00072_457,
      near_prefix_0_join_00073_457,
      near_prefix_0_join_00074_457,
      near_prefix_0_numeric_01367_457,
      near_prefix_0_numeric_01368_457,
      near_prefix_0_numeric_01369_457,
      near_prefix_0_numeric_01370_457,
      near_prefix_0_numeric_01371_457,
      near_prefix_0_numeric_01372_457,
      near_prefix_0_numeric_01373_457,
      near_prefix_0_numeric_01374_457,
      near_prefix_0_numeric_01375_457,
      near_prefix_0_numeric_01376_457,
      near_prefix_0_numeric_01377_457,
      near_prefix_0_numeric_01378_457,
      near_prefix_0_numeric_01379_457, trivial⟩

theorem near_prefix_0_join_00076_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 = [1994594657339799240703, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 8439961874473915773151, 9803234355525965987071, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 17383762203182467708417, 18505519322966204489971] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01380_457,
      near_prefix_0_numeric_01381_457,
      near_prefix_0_numeric_01382_457,
      near_prefix_0_numeric_01383_457,
      near_prefix_0_numeric_01384_457,
      near_prefix_0_numeric_01385_457,
      near_prefix_0_numeric_01386_457,
      near_prefix_0_numeric_01387_457,
      near_prefix_0_numeric_01388_457,
      near_prefix_0_numeric_01389_457,
      near_prefix_0_numeric_01390_457,
      near_prefix_0_numeric_01391_457,
      near_prefix_0_numeric_01392_457, trivial⟩

theorem near_prefix_0_join_00077_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 = [1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151, 9803234355525965987071, 9803234355530954362111, 10953302443211727306751] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01394_457,
      near_prefix_0_numeric_01395_457,
      near_prefix_0_numeric_01396_457,
      near_prefix_0_numeric_01397_457,
      near_prefix_0_numeric_01398_457,
      near_prefix_0_numeric_01399_457,
      near_prefix_0_numeric_01400_457,
      near_prefix_0_numeric_01401_457,
      near_prefix_0_numeric_01402_457,
      near_prefix_0_numeric_01403_457,
      near_prefix_0_numeric_01404_457,
      near_prefix_0_numeric_01405_457,
      near_prefix_0_numeric_01406_457,
      near_prefix_0_numeric_01407_457,
      near_prefix_0_numeric_01408_457, trivial⟩

theorem near_prefix_0_join_00078_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 648147725985517666303 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 648147725985517666303 = [1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01410_457,
      near_prefix_0_numeric_01411_457,
      near_prefix_0_numeric_01412_457,
      near_prefix_0_numeric_01413_457,
      near_prefix_0_numeric_01414_457,
      near_prefix_0_numeric_01415_457,
      near_prefix_0_numeric_01416_457,
      near_prefix_0_numeric_01417_457,
      near_prefix_0_numeric_01418_457,
      near_prefix_0_numeric_01419_457,
      near_prefix_0_numeric_01420_457,
      near_prefix_0_numeric_01421_457,
      near_prefix_0_numeric_01422_457,
      near_prefix_0_numeric_01423_457, trivial⟩

theorem near_prefix_0_join_00079_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 = [487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00076_457,
      near_prefix_0_numeric_01393_457,
      near_prefix_0_join_00077_457,
      near_prefix_0_numeric_01409_457,
      near_prefix_0_join_00078_457,
      near_prefix_0_numeric_01424_457,
      near_prefix_0_numeric_01425_457,
      near_prefix_0_numeric_01426_457,
      near_prefix_0_numeric_01427_457,
      near_prefix_0_numeric_01428_457,
      near_prefix_0_numeric_01429_457,
      near_prefix_0_numeric_01430_457,
      near_prefix_0_numeric_01431_457,
      near_prefix_0_numeric_01432_457,
      near_prefix_0_numeric_01433_457,
      near_prefix_0_numeric_01434_457,
      near_prefix_0_numeric_01435_457,
      near_prefix_0_numeric_01436_457,
      near_prefix_0_numeric_01437_457, trivial⟩

#print axioms near_prefix_0_join_00079_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
