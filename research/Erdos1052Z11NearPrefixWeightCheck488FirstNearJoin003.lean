import Erdos1052Z11NearPrefixWeightCheck488FirstNearJoin002
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0157
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0158
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0159
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0160
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0161
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0162
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0163
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0164
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0165
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0166
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0167
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0168
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0169
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0170
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0171
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0172
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0173
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0174
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0175
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0176
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0177
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0178
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0179
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0180
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0181
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0182
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0183
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0184
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0185
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0186
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0187
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0188
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0189
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0190
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0191
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0192
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0193
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0194
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0195
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0196
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0197
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0198
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0199
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0200
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0201
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0202
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0203
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0204
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0205

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_join_00054_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 = [487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2450808588881491496767, 2721148123422585257983] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00801_488,
      near_prefix_0_numeric_00802_488,
      near_prefix_0_numeric_00803_488,
      near_prefix_0_numeric_00804_488,
      near_prefix_0_numeric_00805_488,
      near_prefix_0_numeric_00806_488,
      near_prefix_0_numeric_00807_488,
      near_prefix_0_numeric_00808_488,
      near_prefix_0_numeric_00809_488,
      near_prefix_0_numeric_00810_488,
      near_prefix_0_numeric_00811_488,
      near_prefix_0_numeric_00812_488,
      near_prefix_0_numeric_00813_488,
      near_prefix_0_numeric_00814_488,
      near_prefix_0_numeric_00815_488,
      near_prefix_0_numeric_00816_488, trivial⟩

theorem near_prefix_0_join_00055_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 = [498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00817_488,
      near_prefix_0_numeric_00818_488,
      near_prefix_0_numeric_00819_488,
      near_prefix_0_numeric_00820_488,
      near_prefix_0_numeric_00821_488,
      near_prefix_0_numeric_00822_488,
      near_prefix_0_numeric_00823_488,
      near_prefix_0_numeric_00824_488,
      near_prefix_0_numeric_00825_488,
      near_prefix_0_numeric_00826_488,
      near_prefix_0_numeric_00827_488,
      near_prefix_0_numeric_00828_488,
      near_prefix_0_numeric_00829_488, trivial⟩

theorem near_prefix_0_join_00056_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 314422407899058274303 498650091216252698623 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 314422407899058274303 498650091216252698623 = [527497616439822516223, 574669824898593973831, 648147725985517666303, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00830_488,
      near_prefix_0_numeric_00831_488,
      near_prefix_0_numeric_00832_488,
      near_prefix_0_numeric_00833_488,
      near_prefix_0_numeric_00834_488,
      near_prefix_0_numeric_00835_488,
      near_prefix_0_numeric_00836_488,
      near_prefix_0_numeric_00837_488,
      near_prefix_0_numeric_00838_488,
      near_prefix_0_numeric_00839_488,
      near_prefix_0_numeric_00840_488,
      near_prefix_0_numeric_00841_488, trivial⟩

theorem near_prefix_0_join_00057_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 = [574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00842_488,
      near_prefix_0_numeric_00843_488,
      near_prefix_0_numeric_00844_488,
      near_prefix_0_numeric_00845_488,
      near_prefix_0_numeric_00846_488,
      near_prefix_0_numeric_00847_488,
      near_prefix_0_numeric_00848_488,
      near_prefix_0_numeric_00849_488,
      near_prefix_0_numeric_00850_488,
      near_prefix_0_numeric_00851_488,
      near_prefix_0_numeric_00852_488,
      near_prefix_0_numeric_00853_488, trivial⟩

theorem near_prefix_0_join_00058_488 : nearPrefixAtFirstCheck488 57541523965341613 25364273089539473407 314422407899058274303 = true := by
  unfold nearPrefixAtFirstCheck488
  have hChoices : nearPrefixSecondChoices488 57541523965341613 25364273089539473407 314422407899058274303 = [342821937246779184127, 383634630657928331263, 421232720687428272127, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00047_488,
      near_prefix_0_join_00053_488,
      near_prefix_0_join_00054_488,
      near_prefix_0_join_00055_488,
      near_prefix_0_join_00056_488,
      near_prefix_0_join_00057_488,
      near_prefix_0_numeric_00854_488,
      near_prefix_0_numeric_00855_488,
      near_prefix_0_numeric_00856_488,
      near_prefix_0_numeric_00857_488,
      near_prefix_0_numeric_00858_488,
      near_prefix_0_numeric_00859_488,
      near_prefix_0_numeric_00860_488,
      near_prefix_0_numeric_00861_488,
      near_prefix_0_numeric_00862_488,
      near_prefix_0_numeric_00863_488, trivial⟩

theorem near_prefix_0_join_00059_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 = [421232720687428272127, 487300670404803166207, 498650091216252698623, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00864_488,
      near_prefix_0_numeric_00865_488,
      near_prefix_0_numeric_00866_488,
      near_prefix_0_numeric_00867_488,
      near_prefix_0_numeric_00868_488,
      near_prefix_0_numeric_00869_488,
      near_prefix_0_numeric_00870_488,
      near_prefix_0_numeric_00871_488,
      near_prefix_0_numeric_00872_488,
      near_prefix_0_numeric_00873_488,
      near_prefix_0_numeric_00874_488,
      near_prefix_0_numeric_00875_488,
      near_prefix_0_numeric_00876_488,
      near_prefix_0_numeric_00877_488,
      near_prefix_0_numeric_00878_488,
      near_prefix_0_numeric_00879_488,
      near_prefix_0_numeric_00880_488,
      near_prefix_0_numeric_00881_488, trivial⟩

theorem near_prefix_0_join_00060_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 = [487300670404803166207, 498650091216252698623, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2450808588881491496767] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00882_488,
      near_prefix_0_numeric_00883_488,
      near_prefix_0_numeric_00884_488,
      near_prefix_0_numeric_00885_488,
      near_prefix_0_numeric_00886_488,
      near_prefix_0_numeric_00887_488,
      near_prefix_0_numeric_00888_488,
      near_prefix_0_numeric_00889_488,
      near_prefix_0_numeric_00890_488,
      near_prefix_0_numeric_00891_488,
      near_prefix_0_numeric_00892_488,
      near_prefix_0_numeric_00893_488,
      near_prefix_0_numeric_00894_488,
      near_prefix_0_numeric_00895_488,
      near_prefix_0_numeric_00896_488, trivial⟩

theorem near_prefix_0_join_00061_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 = [498650091216252698623, 574669824898593973831, 648147725985517666303, 842465452428012702013, 935394667426513682431, 942757631008264484863, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00897_488,
      near_prefix_0_numeric_00898_488,
      near_prefix_0_numeric_00899_488,
      near_prefix_0_numeric_00900_488,
      near_prefix_0_numeric_00901_488,
      near_prefix_0_numeric_00902_488,
      near_prefix_0_numeric_00903_488,
      near_prefix_0_numeric_00904_488,
      near_prefix_0_numeric_00905_488,
      near_prefix_0_numeric_00906_488,
      near_prefix_0_numeric_00907_488,
      near_prefix_0_numeric_00908_488,
      near_prefix_0_numeric_00909_488, trivial⟩

theorem near_prefix_0_join_00062_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 342821937246779184127 498650091216252698623 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 342821937246779184127 498650091216252698623 = [574669824898593973831, 648147725985517666303, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00910_488,
      near_prefix_0_numeric_00911_488,
      near_prefix_0_numeric_00912_488,
      near_prefix_0_numeric_00913_488,
      near_prefix_0_numeric_00914_488,
      near_prefix_0_numeric_00915_488,
      near_prefix_0_numeric_00916_488,
      near_prefix_0_numeric_00917_488,
      near_prefix_0_numeric_00918_488,
      near_prefix_0_numeric_00919_488,
      near_prefix_0_numeric_00920_488,
      near_prefix_0_numeric_00921_488, trivial⟩

theorem near_prefix_0_join_00063_488 : nearPrefixAtFirstCheck488 57541523965341613 25364273089539473407 342821937246779184127 = true := by
  unfold nearPrefixAtFirstCheck488
  have hChoices : nearPrefixSecondChoices488 57541523965341613 25364273089539473407 342821937246779184127 = [383634630657928331263, 421232720687428272127, 487300670404803166207, 498650091216252698623, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00059_488,
      near_prefix_0_join_00060_488,
      near_prefix_0_join_00061_488,
      near_prefix_0_join_00062_488,
      near_prefix_0_numeric_00922_488,
      near_prefix_0_numeric_00923_488,
      near_prefix_0_numeric_00924_488,
      near_prefix_0_numeric_00925_488,
      near_prefix_0_numeric_00926_488,
      near_prefix_0_numeric_00927_488,
      near_prefix_0_numeric_00928_488,
      near_prefix_0_numeric_00929_488,
      near_prefix_0_numeric_00930_488,
      near_prefix_0_numeric_00931_488,
      near_prefix_0_numeric_00932_488, trivial⟩

theorem near_prefix_0_join_00064_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 = true := by
  unfold nearPrefixAtThirdCheck488
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 = [498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00933_488,
      near_prefix_0_numeric_00934_488,
      near_prefix_0_numeric_00935_488,
      near_prefix_0_numeric_00936_488,
      near_prefix_0_numeric_00937_488,
      near_prefix_0_numeric_00938_488,
      near_prefix_0_numeric_00939_488,
      near_prefix_0_numeric_00940_488,
      near_prefix_0_numeric_00941_488,
      near_prefix_0_numeric_00942_488,
      near_prefix_0_numeric_00943_488,
      near_prefix_0_numeric_00944_488,
      near_prefix_0_numeric_00945_488,
      near_prefix_0_numeric_00946_488,
      near_prefix_0_numeric_00947_488,
      near_prefix_0_numeric_00948_488, trivial⟩

theorem near_prefix_0_join_00065_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 498650091216252698623 = true := by
  unfold nearPrefixAtThirdCheck488
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 498650091216252698623 = [527497616439822516223, 574669824898593973831, 648147725985517666303, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00949_488,
      near_prefix_0_numeric_00950_488,
      near_prefix_0_numeric_00951_488,
      near_prefix_0_numeric_00952_488,
      near_prefix_0_numeric_00953_488,
      near_prefix_0_numeric_00954_488,
      near_prefix_0_numeric_00955_488,
      near_prefix_0_numeric_00956_488,
      near_prefix_0_numeric_00957_488,
      near_prefix_0_numeric_00958_488,
      near_prefix_0_numeric_00959_488,
      near_prefix_0_numeric_00960_488,
      near_prefix_0_numeric_00961_488,
      near_prefix_0_numeric_00962_488,
      near_prefix_0_numeric_00963_488, trivial⟩

theorem near_prefix_0_join_00066_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 648147725985517666303 = true := by
  unfold nearPrefixAtThirdCheck488
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 648147725985517666303 = [842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00966_488,
      near_prefix_0_numeric_00967_488,
      near_prefix_0_numeric_00968_488,
      near_prefix_0_numeric_00969_488,
      near_prefix_0_numeric_00970_488,
      near_prefix_0_numeric_00971_488,
      near_prefix_0_numeric_00972_488,
      near_prefix_0_numeric_00973_488,
      near_prefix_0_numeric_00974_488,
      near_prefix_0_numeric_00975_488,
      near_prefix_0_numeric_00976_488,
      near_prefix_0_numeric_00977_488,
      near_prefix_0_numeric_00978_488,
      near_prefix_0_numeric_00979_488, trivial⟩

theorem near_prefix_0_join_00067_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 = [487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2450808588881491496767] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00064_488,
      near_prefix_0_join_00065_488,
      near_prefix_0_numeric_00964_488,
      near_prefix_0_numeric_00965_488,
      near_prefix_0_join_00066_488,
      near_prefix_0_numeric_00980_488,
      near_prefix_0_numeric_00981_488,
      near_prefix_0_numeric_00982_488,
      near_prefix_0_numeric_00983_488,
      near_prefix_0_numeric_00984_488,
      near_prefix_0_numeric_00985_488,
      near_prefix_0_numeric_00986_488,
      near_prefix_0_numeric_00987_488,
      near_prefix_0_numeric_00988_488,
      near_prefix_0_numeric_00989_488,
      near_prefix_0_numeric_00990_488,
      near_prefix_0_numeric_00991_488, trivial⟩

theorem near_prefix_0_join_00068_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 498650091216252698623 = true := by
  unfold nearPrefixAtThirdCheck488
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 498650091216252698623 = [527497616439822516223, 574669824898593973831, 648147725985517666303, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00992_488,
      near_prefix_0_numeric_00993_488,
      near_prefix_0_numeric_00994_488,
      near_prefix_0_numeric_00995_488,
      near_prefix_0_numeric_00996_488,
      near_prefix_0_numeric_00997_488,
      near_prefix_0_numeric_00998_488,
      near_prefix_0_numeric_00999_488,
      near_prefix_0_numeric_01000_488,
      near_prefix_0_numeric_01001_488,
      near_prefix_0_numeric_01002_488,
      near_prefix_0_numeric_01003_488,
      near_prefix_0_numeric_01004_488,
      near_prefix_0_numeric_01005_488, trivial⟩

theorem near_prefix_0_join_00069_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 = [498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00068_488,
      near_prefix_0_numeric_01006_488,
      near_prefix_0_numeric_01007_488,
      near_prefix_0_numeric_01008_488,
      near_prefix_0_numeric_01009_488,
      near_prefix_0_numeric_01010_488,
      near_prefix_0_numeric_01011_488,
      near_prefix_0_numeric_01012_488,
      near_prefix_0_numeric_01013_488,
      near_prefix_0_numeric_01014_488,
      near_prefix_0_numeric_01015_488,
      near_prefix_0_numeric_01016_488,
      near_prefix_0_numeric_01017_488,
      near_prefix_0_numeric_01018_488, trivial⟩

theorem near_prefix_0_join_00070_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 = [527497616439822516223, 574669824898593973831, 648147725985517666303, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01019_488,
      near_prefix_0_numeric_01020_488,
      near_prefix_0_numeric_01021_488,
      near_prefix_0_numeric_01022_488,
      near_prefix_0_numeric_01023_488,
      near_prefix_0_numeric_01024_488,
      near_prefix_0_numeric_01025_488,
      near_prefix_0_numeric_01026_488,
      near_prefix_0_numeric_01027_488,
      near_prefix_0_numeric_01028_488,
      near_prefix_0_numeric_01029_488,
      near_prefix_0_numeric_01030_488,
      near_prefix_0_numeric_01031_488,
      near_prefix_0_numeric_01032_488, trivial⟩

theorem near_prefix_0_join_00071_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 = [574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01033_488,
      near_prefix_0_numeric_01034_488,
      near_prefix_0_numeric_01035_488,
      near_prefix_0_numeric_01036_488,
      near_prefix_0_numeric_01037_488,
      near_prefix_0_numeric_01038_488,
      near_prefix_0_numeric_01039_488,
      near_prefix_0_numeric_01040_488,
      near_prefix_0_numeric_01041_488,
      near_prefix_0_numeric_01042_488,
      near_prefix_0_numeric_01043_488,
      near_prefix_0_numeric_01044_488,
      near_prefix_0_numeric_01045_488, trivial⟩

#print axioms near_prefix_0_join_00071_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
