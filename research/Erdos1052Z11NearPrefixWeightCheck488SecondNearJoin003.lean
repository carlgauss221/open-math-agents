import Erdos1052Z11NearPrefixWeightCheck488SecondNearJoin000
import Erdos1052Z11NearPrefixWeightCheck488SecondNearJoin001
import Erdos1052Z11NearPrefixWeightCheck488SecondNearJoin002
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0150
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0151
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0152
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0153
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0154
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0155
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0156
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0157
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0158
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0159
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0160
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0161
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0162
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0163
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0164
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0165
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0166
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0167
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0168
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0169
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0170
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0171
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0172
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0173
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0174
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0175
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0176
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0177
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0178
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0179
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0180
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0181
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0182
import Erdos1052Z11NearPrefixWeightCheck488SecondNearPage0183

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_join_00054_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 = [527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00726_488,
      near_prefix_2_numeric_00727_488,
      near_prefix_2_numeric_00728_488,
      near_prefix_2_numeric_00729_488,
      near_prefix_2_numeric_00730_488,
      near_prefix_2_numeric_00731_488,
      near_prefix_2_numeric_00732_488,
      near_prefix_2_numeric_00733_488,
      near_prefix_2_numeric_00734_488,
      near_prefix_2_numeric_00735_488,
      near_prefix_2_numeric_00736_488,
      near_prefix_2_numeric_00737_488,
      near_prefix_2_numeric_00738_488, trivial⟩

theorem near_prefix_2_join_00055_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 383634630657928331263 527497616439822516223 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 383634630657928331263 527497616439822516223 = [574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00739_488,
      near_prefix_2_numeric_00740_488,
      near_prefix_2_numeric_00741_488,
      near_prefix_2_numeric_00742_488,
      near_prefix_2_numeric_00743_488,
      near_prefix_2_numeric_00744_488,
      near_prefix_2_numeric_00745_488,
      near_prefix_2_numeric_00746_488,
      near_prefix_2_numeric_00747_488,
      near_prefix_2_numeric_00748_488,
      near_prefix_2_numeric_00749_488,
      near_prefix_2_numeric_00750_488,
      near_prefix_2_numeric_00751_488, trivial⟩

theorem near_prefix_2_join_00056_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 383634630657928331263 574669824898593973831 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 383634630657928331263 574669824898593973831 = [648147725985517666303, 921302829984080986111, 942757631008264484863, 1149339649797187947661, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00752_488,
      near_prefix_2_numeric_00753_488,
      near_prefix_2_numeric_00754_488,
      near_prefix_2_numeric_00755_488,
      near_prefix_2_numeric_00756_488,
      near_prefix_2_numeric_00757_488,
      near_prefix_2_numeric_00758_488,
      near_prefix_2_numeric_00759_488,
      near_prefix_2_numeric_00760_488,
      near_prefix_2_numeric_00761_488,
      near_prefix_2_numeric_00762_488, trivial⟩

theorem near_prefix_2_join_00057_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 383634630657928331263 648147725985517666303 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 383634630657928331263 648147725985517666303 = [891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00763_488,
      near_prefix_2_numeric_00764_488,
      near_prefix_2_numeric_00765_488,
      near_prefix_2_numeric_00766_488,
      near_prefix_2_numeric_00767_488,
      near_prefix_2_numeric_00768_488,
      near_prefix_2_numeric_00769_488,
      near_prefix_2_numeric_00770_488,
      near_prefix_2_numeric_00771_488,
      near_prefix_2_numeric_00772_488,
      near_prefix_2_numeric_00773_488, trivial⟩

theorem near_prefix_2_join_00058_488 : nearPrefixAtFirstCheck488 57541523968855453 25364273089539473407 383634630657928331263 = true := by
  unfold nearPrefixAtFirstCheck488
  have hChoices : nearPrefixSecondChoices488 57541523968855453 25364273089539473407 383634630657928331263 = [421232720687428272127, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_join_00053_488,
      near_prefix_2_join_00054_488,
      near_prefix_2_join_00055_488,
      near_prefix_2_join_00056_488,
      near_prefix_2_join_00057_488,
      near_prefix_2_numeric_00774_488,
      near_prefix_2_numeric_00775_488,
      near_prefix_2_numeric_00776_488,
      near_prefix_2_numeric_00777_488,
      near_prefix_2_numeric_00778_488,
      near_prefix_2_numeric_00779_488,
      near_prefix_2_numeric_00780_488,
      near_prefix_2_numeric_00781_488,
      near_prefix_2_numeric_00782_488,
      near_prefix_2_numeric_00783_488, trivial⟩

theorem near_prefix_2_join_00059_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 421232720687428272127 487300670404803166207 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 421232720687428272127 487300670404803166207 = [527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00784_488,
      near_prefix_2_numeric_00785_488,
      near_prefix_2_numeric_00786_488,
      near_prefix_2_numeric_00787_488,
      near_prefix_2_numeric_00788_488,
      near_prefix_2_numeric_00789_488,
      near_prefix_2_numeric_00790_488,
      near_prefix_2_numeric_00791_488,
      near_prefix_2_numeric_00792_488,
      near_prefix_2_numeric_00793_488,
      near_prefix_2_numeric_00794_488,
      near_prefix_2_numeric_00795_488, trivial⟩

theorem near_prefix_2_join_00060_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 421232720687428272127 527497616439822516223 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 421232720687428272127 527497616439822516223 = [574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00796_488,
      near_prefix_2_numeric_00797_488,
      near_prefix_2_numeric_00798_488,
      near_prefix_2_numeric_00799_488,
      near_prefix_2_numeric_00800_488,
      near_prefix_2_numeric_00801_488,
      near_prefix_2_numeric_00802_488,
      near_prefix_2_numeric_00803_488,
      near_prefix_2_numeric_00804_488,
      near_prefix_2_numeric_00805_488,
      near_prefix_2_numeric_00806_488,
      near_prefix_2_numeric_00807_488, trivial⟩

theorem near_prefix_2_join_00061_488 : nearPrefixAtFirstCheck488 57541523968855453 25364273089539473407 421232720687428272127 = true := by
  unfold nearPrefixAtFirstCheck488
  have hChoices : nearPrefixSecondChoices488 57541523968855453 25364273089539473407 421232720687428272127 = [487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_join_00059_488,
      near_prefix_2_join_00060_488,
      near_prefix_2_numeric_00808_488,
      near_prefix_2_numeric_00809_488,
      near_prefix_2_numeric_00810_488,
      near_prefix_2_numeric_00811_488,
      near_prefix_2_numeric_00812_488,
      near_prefix_2_numeric_00813_488,
      near_prefix_2_numeric_00814_488,
      near_prefix_2_numeric_00815_488,
      near_prefix_2_numeric_00816_488,
      near_prefix_2_numeric_00817_488,
      near_prefix_2_numeric_00818_488, trivial⟩

theorem near_prefix_2_join_00062_488 : nearPrefixAtFirstCheck488 57541523968855453 25364273089539473407 487300670404803166207 = true := by
  unfold nearPrefixAtFirstCheck488
  have hChoices : nearPrefixSecondChoices488 57541523968855453 25364273089539473407 487300670404803166207 = [527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00819_488,
      near_prefix_2_numeric_00820_488,
      near_prefix_2_numeric_00821_488,
      near_prefix_2_numeric_00822_488,
      near_prefix_2_numeric_00823_488,
      near_prefix_2_numeric_00824_488,
      near_prefix_2_numeric_00825_488,
      near_prefix_2_numeric_00826_488,
      near_prefix_2_numeric_00827_488, trivial⟩

theorem near_prefix_2_join_00063_488 : nearPrefixAtFirstCheck488 57541523968855453 25364273089539473407 527497616439822516223 = true := by
  unfold nearPrefixAtFirstCheck488
  have hChoices : nearPrefixSecondChoices488 57541523968855453 25364273089539473407 527497616439822516223 = [574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00828_488,
      near_prefix_2_numeric_00829_488,
      near_prefix_2_numeric_00830_488,
      near_prefix_2_numeric_00831_488,
      near_prefix_2_numeric_00832_488,
      near_prefix_2_numeric_00833_488,
      near_prefix_2_numeric_00834_488,
      near_prefix_2_numeric_00835_488,
      near_prefix_2_numeric_00836_488, trivial⟩

theorem near_prefix_2_join_00064_488 : nearPrefixAtFirstCheck488 57541523968855453 25364273089539473407 574669824898593973831 = true := by
  unfold nearPrefixAtFirstCheck488
  have hChoices : nearPrefixSecondChoices488 57541523968855453 25364273089539473407 574669824898593973831 = [648147725985517666303, 921302829984080986111, 942757631008264484863, 1149339649797187947661, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00837_488,
      near_prefix_2_numeric_00838_488,
      near_prefix_2_numeric_00839_488,
      near_prefix_2_numeric_00840_488,
      near_prefix_2_numeric_00841_488,
      near_prefix_2_numeric_00842_488,
      near_prefix_2_numeric_00843_488,
      near_prefix_2_numeric_00844_488, trivial⟩

theorem near_prefix_2_join_00065_488 : nearPrefixAtFirstCheck488 57541523968855453 25364273089539473407 648147725985517666303 = true := by
  unfold nearPrefixAtFirstCheck488
  have hChoices : nearPrefixSecondChoices488 57541523968855453 25364273089539473407 648147725985517666303 = [891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00845_488,
      near_prefix_2_numeric_00846_488,
      near_prefix_2_numeric_00847_488,
      near_prefix_2_numeric_00848_488,
      near_prefix_2_numeric_00849_488,
      near_prefix_2_numeric_00850_488, trivial⟩

theorem near_prefix_2_join_00066_488 : nearPrefixProfileCheck488 57541523968855453 25364273089539473407  = true := by
  unfold nearPrefixProfileCheck488
  have hChoices : nearPrefixFirstChoices488 57541523968855453 25364273089539473407  = [117845041088275939327, 177917354031751407391, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 421232720687428272127, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_join_00011_488,
      near_prefix_2_join_00021_488,
      near_prefix_2_join_00038_488,
      near_prefix_2_join_00048_488,
      near_prefix_2_join_00051_488,
      near_prefix_2_join_00058_488,
      near_prefix_2_join_00061_488,
      near_prefix_2_join_00062_488,
      near_prefix_2_join_00063_488,
      near_prefix_2_join_00064_488,
      near_prefix_2_join_00065_488,
      near_prefix_2_numeric_00851_488,
      near_prefix_2_numeric_00852_488,
      near_prefix_2_numeric_00853_488,
      near_prefix_2_numeric_00854_488,
      near_prefix_2_numeric_00855_488,
      near_prefix_2_numeric_00856_488, trivial⟩

#print axioms near_prefix_2_join_00066_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
