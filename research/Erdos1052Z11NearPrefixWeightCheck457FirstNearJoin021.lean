import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin018
import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin020
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0303
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0304
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0305
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0306
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0307
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0308
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0309
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0310
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0311
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0312
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0313
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0314
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0315

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_join_00105_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 = [574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01827_457,
      near_prefix_0_numeric_01828_457,
      near_prefix_0_numeric_01829_457,
      near_prefix_0_numeric_01830_457,
      near_prefix_0_numeric_01831_457,
      near_prefix_0_numeric_01832_457,
      near_prefix_0_numeric_01833_457,
      near_prefix_0_numeric_01834_457,
      near_prefix_0_numeric_01835_457,
      near_prefix_0_numeric_01836_457,
      near_prefix_0_numeric_01837_457,
      near_prefix_0_numeric_01838_457, trivial⟩

theorem near_prefix_0_join_00106_457 : nearPrefixAtFirstCheck457 57541523965341613 25364273089539473407 314422407899058274303 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523965341613 25364273089539473407 314422407899058274303 = [342821937246779184127, 383634630657928331263, 421232720687428272127, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00092_457,
      near_prefix_0_join_00101_457,
      near_prefix_0_join_00102_457,
      near_prefix_0_join_00103_457,
      near_prefix_0_join_00104_457,
      near_prefix_0_join_00105_457,
      near_prefix_0_numeric_01839_457,
      near_prefix_0_numeric_01840_457,
      near_prefix_0_numeric_01841_457,
      near_prefix_0_numeric_01842_457,
      near_prefix_0_numeric_01843_457,
      near_prefix_0_numeric_01844_457,
      near_prefix_0_numeric_01845_457,
      near_prefix_0_numeric_01846_457,
      near_prefix_0_numeric_01847_457,
      near_prefix_0_numeric_01848_457, trivial⟩

theorem near_prefix_0_join_00107_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 = [842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01849_457,
      near_prefix_0_numeric_01850_457,
      near_prefix_0_numeric_01851_457,
      near_prefix_0_numeric_01852_457,
      near_prefix_0_numeric_01853_457,
      near_prefix_0_numeric_01854_457,
      near_prefix_0_numeric_01855_457,
      near_prefix_0_numeric_01856_457,
      near_prefix_0_numeric_01857_457,
      near_prefix_0_numeric_01858_457,
      near_prefix_0_numeric_01859_457,
      near_prefix_0_numeric_01860_457,
      near_prefix_0_numeric_01861_457,
      near_prefix_0_numeric_01862_457,
      near_prefix_0_numeric_01863_457, trivial⟩

theorem near_prefix_0_join_00108_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 = [574669824898593973831, 648147725985517666303, 842465452428012702013, 935394667426513682431, 942757631008264484863, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01864_457,
      near_prefix_0_numeric_01865_457,
      near_prefix_0_numeric_01866_457,
      near_prefix_0_numeric_01867_457,
      near_prefix_0_numeric_01868_457,
      near_prefix_0_numeric_01869_457,
      near_prefix_0_numeric_01870_457,
      near_prefix_0_numeric_01871_457,
      near_prefix_0_numeric_01872_457,
      near_prefix_0_numeric_01873_457,
      near_prefix_0_numeric_01874_457,
      near_prefix_0_numeric_01875_457,
      near_prefix_0_numeric_01876_457,
      near_prefix_0_numeric_01877_457,
      near_prefix_0_numeric_01878_457,
      near_prefix_0_numeric_01879_457, trivial⟩

theorem near_prefix_0_join_00109_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 498650091216252698623 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 498650091216252698623 = [574669824898593973831, 648147725985517666303, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01880_457,
      near_prefix_0_numeric_01881_457,
      near_prefix_0_numeric_01882_457,
      near_prefix_0_numeric_01883_457,
      near_prefix_0_numeric_01884_457,
      near_prefix_0_numeric_01885_457,
      near_prefix_0_numeric_01886_457,
      near_prefix_0_numeric_01887_457,
      near_prefix_0_numeric_01888_457,
      near_prefix_0_numeric_01889_457,
      near_prefix_0_numeric_01890_457,
      near_prefix_0_numeric_01891_457,
      near_prefix_0_numeric_01892_457,
      near_prefix_0_numeric_01893_457,
      near_prefix_0_numeric_01894_457,
      near_prefix_0_numeric_01895_457, trivial⟩

#print axioms near_prefix_0_join_00109_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
