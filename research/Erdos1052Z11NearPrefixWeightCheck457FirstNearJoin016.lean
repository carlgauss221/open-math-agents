import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0232
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0233
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0234
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0235
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0236
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0237
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0238
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0239
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0240
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0241
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0242
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0243
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0244

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_join_00080_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 = [1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 8439961874473915773151, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01438_457,
      near_prefix_0_numeric_01439_457,
      near_prefix_0_numeric_01440_457,
      near_prefix_0_numeric_01441_457,
      near_prefix_0_numeric_01442_457,
      near_prefix_0_numeric_01443_457,
      near_prefix_0_numeric_01444_457,
      near_prefix_0_numeric_01445_457,
      near_prefix_0_numeric_01446_457,
      near_prefix_0_numeric_01447_457,
      near_prefix_0_numeric_01448_457,
      near_prefix_0_numeric_01449_457,
      near_prefix_0_numeric_01450_457,
      near_prefix_0_numeric_01451_457,
      near_prefix_0_numeric_01452_457, trivial⟩

theorem near_prefix_0_join_00081_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 527497616439822516223 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 527497616439822516223 = [1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 8439961874473915773151, 9803234355525965987071, 9803234355530954362111] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01453_457,
      near_prefix_0_numeric_01454_457,
      near_prefix_0_numeric_01455_457,
      near_prefix_0_numeric_01456_457,
      near_prefix_0_numeric_01457_457,
      near_prefix_0_numeric_01458_457,
      near_prefix_0_numeric_01459_457,
      near_prefix_0_numeric_01460_457,
      near_prefix_0_numeric_01461_457,
      near_prefix_0_numeric_01462_457,
      near_prefix_0_numeric_01463_457,
      near_prefix_0_numeric_01464_457,
      near_prefix_0_numeric_01465_457,
      near_prefix_0_numeric_01466_457, trivial⟩

theorem near_prefix_0_join_00082_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 648147725985517666303 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 648147725985517666303 = [842465452428012702013, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01468_457,
      near_prefix_0_numeric_01469_457,
      near_prefix_0_numeric_01470_457,
      near_prefix_0_numeric_01471_457,
      near_prefix_0_numeric_01472_457,
      near_prefix_0_numeric_01473_457,
      near_prefix_0_numeric_01474_457,
      near_prefix_0_numeric_01475_457,
      near_prefix_0_numeric_01476_457,
      near_prefix_0_numeric_01477_457,
      near_prefix_0_numeric_01478_457,
      near_prefix_0_numeric_01479_457,
      near_prefix_0_numeric_01480_457,
      near_prefix_0_numeric_01481_457,
      near_prefix_0_numeric_01482_457, trivial⟩

theorem near_prefix_0_join_00083_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 = [498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00080_457,
      near_prefix_0_join_00081_457,
      near_prefix_0_numeric_01467_457,
      near_prefix_0_join_00082_457,
      near_prefix_0_numeric_01483_457,
      near_prefix_0_numeric_01484_457,
      near_prefix_0_numeric_01485_457,
      near_prefix_0_numeric_01486_457,
      near_prefix_0_numeric_01487_457,
      near_prefix_0_numeric_01488_457,
      near_prefix_0_numeric_01489_457,
      near_prefix_0_numeric_01490_457,
      near_prefix_0_numeric_01491_457,
      near_prefix_0_numeric_01492_457,
      near_prefix_0_numeric_01493_457,
      near_prefix_0_numeric_01494_457,
      near_prefix_0_numeric_01495_457, trivial⟩

theorem near_prefix_0_join_00084_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 = [921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01498_457,
      near_prefix_0_numeric_01499_457,
      near_prefix_0_numeric_01500_457,
      near_prefix_0_numeric_01501_457,
      near_prefix_0_numeric_01502_457,
      near_prefix_0_numeric_01503_457,
      near_prefix_0_numeric_01504_457,
      near_prefix_0_numeric_01505_457,
      near_prefix_0_numeric_01506_457,
      near_prefix_0_numeric_01507_457,
      near_prefix_0_numeric_01508_457,
      near_prefix_0_numeric_01509_457,
      near_prefix_0_numeric_01510_457,
      near_prefix_0_numeric_01511_457,
      near_prefix_0_numeric_01512_457,
      near_prefix_0_numeric_01513_457, trivial⟩

#print axioms near_prefix_0_join_00084_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
