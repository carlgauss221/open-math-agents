import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin006
import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin008
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0123
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0125
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0126
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0127
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0128
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0129
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0130
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0131
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0132
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0133
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0134
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0135
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0136
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0137
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0138
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0139

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_join_00045_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 = [574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00693_457,
      near_prefix_0_join_00044_457,
      near_prefix_0_numeric_00706_457,
      near_prefix_0_numeric_00707_457,
      near_prefix_0_numeric_00708_457,
      near_prefix_0_numeric_00709_457,
      near_prefix_0_numeric_00710_457,
      near_prefix_0_numeric_00711_457,
      near_prefix_0_numeric_00712_457,
      near_prefix_0_numeric_00713_457,
      near_prefix_0_numeric_00714_457,
      near_prefix_0_numeric_00715_457,
      near_prefix_0_numeric_00716_457,
      near_prefix_0_numeric_00717_457,
      near_prefix_0_numeric_00718_457,
      near_prefix_0_numeric_00719_457,
      near_prefix_0_numeric_00720_457,
      near_prefix_0_numeric_00721_457, trivial⟩

theorem near_prefix_0_join_00046_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 = [648147725985517666303, 842465452428012702013, 921302829984080986111, 942757631008264484863, 1149339649797187947661, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00722_457,
      near_prefix_0_numeric_00723_457,
      near_prefix_0_numeric_00724_457,
      near_prefix_0_numeric_00725_457,
      near_prefix_0_numeric_00726_457,
      near_prefix_0_numeric_00727_457,
      near_prefix_0_numeric_00728_457,
      near_prefix_0_numeric_00729_457,
      near_prefix_0_numeric_00730_457,
      near_prefix_0_numeric_00731_457,
      near_prefix_0_numeric_00732_457,
      near_prefix_0_numeric_00733_457,
      near_prefix_0_numeric_00734_457,
      near_prefix_0_numeric_00735_457, trivial⟩

theorem near_prefix_0_join_00047_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 = [842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00736_457,
      near_prefix_0_numeric_00737_457,
      near_prefix_0_numeric_00738_457,
      near_prefix_0_numeric_00739_457,
      near_prefix_0_numeric_00740_457,
      near_prefix_0_numeric_00741_457,
      near_prefix_0_numeric_00742_457,
      near_prefix_0_numeric_00743_457,
      near_prefix_0_numeric_00744_457,
      near_prefix_0_numeric_00745_457,
      near_prefix_0_numeric_00746_457,
      near_prefix_0_numeric_00747_457,
      near_prefix_0_numeric_00748_457,
      near_prefix_0_numeric_00749_457,
      near_prefix_0_numeric_00750_457,
      near_prefix_0_numeric_00751_457,
      near_prefix_0_numeric_00752_457, trivial⟩

theorem near_prefix_0_join_00048_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 177917354031751407391 921302829984080986111 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 177917354031751407391 921302829984080986111 = [935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00754_457,
      near_prefix_0_numeric_00755_457,
      near_prefix_0_numeric_00756_457,
      near_prefix_0_numeric_00757_457,
      near_prefix_0_numeric_00758_457,
      near_prefix_0_numeric_00759_457,
      near_prefix_0_numeric_00760_457,
      near_prefix_0_numeric_00761_457,
      near_prefix_0_numeric_00762_457,
      near_prefix_0_numeric_00763_457,
      near_prefix_0_numeric_00764_457,
      near_prefix_0_numeric_00765_457, trivial⟩

theorem near_prefix_0_join_00049_457 : nearPrefixAtFirstCheck457 57541523965341613 25364273089539473407 177917354031751407391 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523965341613 25364273089539473407 177917354031751407391 = [314422407899058274303, 342821937246779184127, 383634630657928331263, 421232720687428272127, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00031_457,
      near_prefix_0_join_00032_457,
      near_prefix_0_join_00040_457,
      near_prefix_0_join_00041_457,
      near_prefix_0_join_00042_457,
      near_prefix_0_join_00043_457,
      near_prefix_0_join_00045_457,
      near_prefix_0_join_00046_457,
      near_prefix_0_join_00047_457,
      near_prefix_0_numeric_00753_457,
      near_prefix_0_join_00048_457,
      near_prefix_0_numeric_00766_457,
      near_prefix_0_numeric_00767_457,
      near_prefix_0_numeric_00768_457,
      near_prefix_0_numeric_00769_457,
      near_prefix_0_numeric_00770_457,
      near_prefix_0_numeric_00771_457,
      near_prefix_0_numeric_00772_457,
      near_prefix_0_numeric_00773_457,
      near_prefix_0_numeric_00774_457,
      near_prefix_0_numeric_00775_457,
      near_prefix_0_numeric_00776_457,
      near_prefix_0_numeric_00777_457,
      near_prefix_0_numeric_00778_457, trivial⟩

#print axioms near_prefix_0_join_00049_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
