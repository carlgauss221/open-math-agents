import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin018
import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin019
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0286
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0287
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0288
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0289
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0290
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0291
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0292
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0293
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0294
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0295
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0296
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0297
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0298
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0299
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0300
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0301
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0302
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0303

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_join_00100_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 648147725985517666303 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 648147725985517666303 = [842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01758_457,
      near_prefix_0_numeric_01759_457,
      near_prefix_0_numeric_01760_457,
      near_prefix_0_numeric_01761_457,
      near_prefix_0_numeric_01762_457,
      near_prefix_0_numeric_01763_457,
      near_prefix_0_numeric_01764_457,
      near_prefix_0_numeric_01765_457,
      near_prefix_0_numeric_01766_457,
      near_prefix_0_numeric_01767_457,
      near_prefix_0_numeric_01768_457,
      near_prefix_0_numeric_01769_457,
      near_prefix_0_numeric_01770_457,
      near_prefix_0_numeric_01771_457,
      near_prefix_0_numeric_01772_457, trivial⟩

theorem near_prefix_0_join_00101_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 = [421232720687428272127, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00093_457,
      near_prefix_0_join_00095_457,
      near_prefix_0_join_00097_457,
      near_prefix_0_join_00098_457,
      near_prefix_0_join_00099_457,
      near_prefix_0_join_00100_457,
      near_prefix_0_numeric_01773_457,
      near_prefix_0_numeric_01774_457,
      near_prefix_0_numeric_01775_457,
      near_prefix_0_numeric_01776_457,
      near_prefix_0_numeric_01777_457,
      near_prefix_0_numeric_01778_457,
      near_prefix_0_numeric_01779_457,
      near_prefix_0_numeric_01780_457,
      near_prefix_0_numeric_01781_457,
      near_prefix_0_numeric_01782_457,
      near_prefix_0_numeric_01783_457,
      near_prefix_0_numeric_01784_457,
      near_prefix_0_numeric_01785_457, trivial⟩

theorem near_prefix_0_join_00102_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 = [487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2450808588881491496767, 2721148123422585257983] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01786_457,
      near_prefix_0_numeric_01787_457,
      near_prefix_0_numeric_01788_457,
      near_prefix_0_numeric_01789_457,
      near_prefix_0_numeric_01790_457,
      near_prefix_0_numeric_01791_457,
      near_prefix_0_numeric_01792_457,
      near_prefix_0_numeric_01793_457,
      near_prefix_0_numeric_01794_457,
      near_prefix_0_numeric_01795_457,
      near_prefix_0_numeric_01796_457,
      near_prefix_0_numeric_01797_457,
      near_prefix_0_numeric_01798_457,
      near_prefix_0_numeric_01799_457,
      near_prefix_0_numeric_01800_457,
      near_prefix_0_numeric_01801_457, trivial⟩

theorem near_prefix_0_join_00103_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 = [498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01802_457,
      near_prefix_0_numeric_01803_457,
      near_prefix_0_numeric_01804_457,
      near_prefix_0_numeric_01805_457,
      near_prefix_0_numeric_01806_457,
      near_prefix_0_numeric_01807_457,
      near_prefix_0_numeric_01808_457,
      near_prefix_0_numeric_01809_457,
      near_prefix_0_numeric_01810_457,
      near_prefix_0_numeric_01811_457,
      near_prefix_0_numeric_01812_457,
      near_prefix_0_numeric_01813_457,
      near_prefix_0_numeric_01814_457, trivial⟩

theorem near_prefix_0_join_00104_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 314422407899058274303 498650091216252698623 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 314422407899058274303 498650091216252698623 = [527497616439822516223, 574669824898593973831, 648147725985517666303, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01815_457,
      near_prefix_0_numeric_01816_457,
      near_prefix_0_numeric_01817_457,
      near_prefix_0_numeric_01818_457,
      near_prefix_0_numeric_01819_457,
      near_prefix_0_numeric_01820_457,
      near_prefix_0_numeric_01821_457,
      near_prefix_0_numeric_01822_457,
      near_prefix_0_numeric_01823_457,
      near_prefix_0_numeric_01824_457,
      near_prefix_0_numeric_01825_457,
      near_prefix_0_numeric_01826_457, trivial⟩

#print axioms near_prefix_0_join_00104_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
