import Erdos1052Z11NearPrefixWeightCheck488FirstNearJoin000
import Erdos1052Z11NearPrefixWeightCheck488FirstNearJoin001
import Erdos1052Z11NearPrefixWeightCheck488FirstNearJoin002
import Erdos1052Z11NearPrefixWeightCheck488FirstNearJoin003
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0206
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0207
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0208
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0209
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0210
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0211
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0212
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0213
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0214
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0215
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0216
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0217
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0218
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0219
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0220
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0221
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0222
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0223
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0224
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0225
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0226
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0227
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0228
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0229
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0230
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0231
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0232
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0233
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0234
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0235
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0236
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0237
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0238
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0239
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0240
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0241
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0242
import Erdos1052Z11NearPrefixWeightCheck488FirstNearPage0243

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_join_00072_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 383634630657928331263 574669824898593973831 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 383634630657928331263 574669824898593973831 = [648147725985517666303, 842465452428012702013, 921302829984080986111, 942757631008264484863, 1149339649797187947661, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01046_488,
      near_prefix_0_numeric_01047_488,
      near_prefix_0_numeric_01048_488,
      near_prefix_0_numeric_01049_488,
      near_prefix_0_numeric_01050_488,
      near_prefix_0_numeric_01051_488,
      near_prefix_0_numeric_01052_488,
      near_prefix_0_numeric_01053_488,
      near_prefix_0_numeric_01054_488,
      near_prefix_0_numeric_01055_488,
      near_prefix_0_numeric_01056_488,
      near_prefix_0_numeric_01057_488, trivial⟩

theorem near_prefix_0_join_00073_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 383634630657928331263 648147725985517666303 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 383634630657928331263 648147725985517666303 = [842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01058_488,
      near_prefix_0_numeric_01059_488,
      near_prefix_0_numeric_01060_488,
      near_prefix_0_numeric_01061_488,
      near_prefix_0_numeric_01062_488,
      near_prefix_0_numeric_01063_488,
      near_prefix_0_numeric_01064_488,
      near_prefix_0_numeric_01065_488,
      near_prefix_0_numeric_01066_488,
      near_prefix_0_numeric_01067_488,
      near_prefix_0_numeric_01068_488, trivial⟩

theorem near_prefix_0_join_00074_488 : nearPrefixAtFirstCheck488 57541523965341613 25364273089539473407 383634630657928331263 = true := by
  unfold nearPrefixAtFirstCheck488
  have hChoices : nearPrefixSecondChoices488 57541523965341613 25364273089539473407 383634630657928331263 = [421232720687428272127, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00067_488,
      near_prefix_0_join_00069_488,
      near_prefix_0_join_00070_488,
      near_prefix_0_join_00071_488,
      near_prefix_0_join_00072_488,
      near_prefix_0_join_00073_488,
      near_prefix_0_numeric_01069_488,
      near_prefix_0_numeric_01070_488,
      near_prefix_0_numeric_01071_488,
      near_prefix_0_numeric_01072_488,
      near_prefix_0_numeric_01073_488,
      near_prefix_0_numeric_01074_488,
      near_prefix_0_numeric_01075_488,
      near_prefix_0_numeric_01076_488,
      near_prefix_0_numeric_01077_488,
      near_prefix_0_numeric_01078_488, trivial⟩

theorem near_prefix_0_join_00075_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 = [498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01079_488,
      near_prefix_0_numeric_01080_488,
      near_prefix_0_numeric_01081_488,
      near_prefix_0_numeric_01082_488,
      near_prefix_0_numeric_01083_488,
      near_prefix_0_numeric_01084_488,
      near_prefix_0_numeric_01085_488,
      near_prefix_0_numeric_01086_488,
      near_prefix_0_numeric_01087_488,
      near_prefix_0_numeric_01088_488,
      near_prefix_0_numeric_01089_488,
      near_prefix_0_numeric_01090_488,
      near_prefix_0_numeric_01091_488, trivial⟩

theorem near_prefix_0_join_00076_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 = [527497616439822516223, 574669824898593973831, 648147725985517666303, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01092_488,
      near_prefix_0_numeric_01093_488,
      near_prefix_0_numeric_01094_488,
      near_prefix_0_numeric_01095_488,
      near_prefix_0_numeric_01096_488,
      near_prefix_0_numeric_01097_488,
      near_prefix_0_numeric_01098_488,
      near_prefix_0_numeric_01099_488,
      near_prefix_0_numeric_01100_488,
      near_prefix_0_numeric_01101_488,
      near_prefix_0_numeric_01102_488,
      near_prefix_0_numeric_01103_488,
      near_prefix_0_numeric_01104_488, trivial⟩

theorem near_prefix_0_join_00077_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 421232720687428272127 527497616439822516223 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 421232720687428272127 527497616439822516223 = [574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01105_488,
      near_prefix_0_numeric_01106_488,
      near_prefix_0_numeric_01107_488,
      near_prefix_0_numeric_01108_488,
      near_prefix_0_numeric_01109_488,
      near_prefix_0_numeric_01110_488,
      near_prefix_0_numeric_01111_488,
      near_prefix_0_numeric_01112_488,
      near_prefix_0_numeric_01113_488,
      near_prefix_0_numeric_01114_488,
      near_prefix_0_numeric_01115_488,
      near_prefix_0_numeric_01116_488, trivial⟩

theorem near_prefix_0_join_00078_488 : nearPrefixAtFirstCheck488 57541523965341613 25364273089539473407 421232720687428272127 = true := by
  unfold nearPrefixAtFirstCheck488
  have hChoices : nearPrefixSecondChoices488 57541523965341613 25364273089539473407 421232720687428272127 = [487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00075_488,
      near_prefix_0_join_00076_488,
      near_prefix_0_join_00077_488,
      near_prefix_0_numeric_01117_488,
      near_prefix_0_numeric_01118_488,
      near_prefix_0_numeric_01119_488,
      near_prefix_0_numeric_01120_488,
      near_prefix_0_numeric_01121_488,
      near_prefix_0_numeric_01122_488,
      near_prefix_0_numeric_01123_488,
      near_prefix_0_numeric_01124_488,
      near_prefix_0_numeric_01125_488,
      near_prefix_0_numeric_01126_488,
      near_prefix_0_numeric_01127_488, trivial⟩

theorem near_prefix_0_join_00079_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 487300670404803166207 498650091216252698623 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 487300670404803166207 498650091216252698623 = [527497616439822516223, 574669824898593973831, 648147725985517666303, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01128_488,
      near_prefix_0_numeric_01129_488,
      near_prefix_0_numeric_01130_488,
      near_prefix_0_numeric_01131_488,
      near_prefix_0_numeric_01132_488,
      near_prefix_0_numeric_01133_488,
      near_prefix_0_numeric_01134_488,
      near_prefix_0_numeric_01135_488,
      near_prefix_0_numeric_01136_488,
      near_prefix_0_numeric_01137_488,
      near_prefix_0_numeric_01138_488, trivial⟩

theorem near_prefix_0_join_00080_488 : nearPrefixAtFirstCheck488 57541523965341613 25364273089539473407 487300670404803166207 = true := by
  unfold nearPrefixAtFirstCheck488
  have hChoices : nearPrefixSecondChoices488 57541523965341613 25364273089539473407 487300670404803166207 = [498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00079_488,
      near_prefix_0_numeric_01139_488,
      near_prefix_0_numeric_01140_488,
      near_prefix_0_numeric_01141_488,
      near_prefix_0_numeric_01142_488,
      near_prefix_0_numeric_01143_488,
      near_prefix_0_numeric_01144_488,
      near_prefix_0_numeric_01145_488,
      near_prefix_0_numeric_01146_488,
      near_prefix_0_numeric_01147_488, trivial⟩

theorem near_prefix_0_join_00081_488 : nearPrefixAtFirstCheck488 57541523965341613 25364273089539473407 498650091216252698623 = true := by
  unfold nearPrefixAtFirstCheck488
  have hChoices : nearPrefixSecondChoices488 57541523965341613 25364273089539473407 498650091216252698623 = [527497616439822516223, 574669824898593973831, 648147725985517666303, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01148_488,
      near_prefix_0_numeric_01149_488,
      near_prefix_0_numeric_01150_488,
      near_prefix_0_numeric_01151_488,
      near_prefix_0_numeric_01152_488,
      near_prefix_0_numeric_01153_488,
      near_prefix_0_numeric_01154_488,
      near_prefix_0_numeric_01155_488,
      near_prefix_0_numeric_01156_488,
      near_prefix_0_numeric_01157_488, trivial⟩

theorem near_prefix_0_join_00082_488 : nearPrefixAtFirstCheck488 57541523965341613 25364273089539473407 527497616439822516223 = true := by
  unfold nearPrefixAtFirstCheck488
  have hChoices : nearPrefixSecondChoices488 57541523965341613 25364273089539473407 527497616439822516223 = [574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01158_488,
      near_prefix_0_numeric_01159_488,
      near_prefix_0_numeric_01160_488,
      near_prefix_0_numeric_01161_488,
      near_prefix_0_numeric_01162_488,
      near_prefix_0_numeric_01163_488,
      near_prefix_0_numeric_01164_488,
      near_prefix_0_numeric_01165_488,
      near_prefix_0_numeric_01166_488, trivial⟩

theorem near_prefix_0_join_00083_488 : nearPrefixAtFirstCheck488 57541523965341613 25364273089539473407 574669824898593973831 = true := by
  unfold nearPrefixAtFirstCheck488
  have hChoices : nearPrefixSecondChoices488 57541523965341613 25364273089539473407 574669824898593973831 = [648147725985517666303, 842465452428012702013, 921302829984080986111, 942757631008264484863, 1149339649797187947661, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01167_488,
      near_prefix_0_numeric_01168_488,
      near_prefix_0_numeric_01169_488,
      near_prefix_0_numeric_01170_488,
      near_prefix_0_numeric_01171_488,
      near_prefix_0_numeric_01172_488,
      near_prefix_0_numeric_01173_488,
      near_prefix_0_numeric_01174_488,
      near_prefix_0_numeric_01175_488, trivial⟩

theorem near_prefix_0_join_00084_488 : nearPrefixAtFirstCheck488 57541523965341613 25364273089539473407 648147725985517666303 = true := by
  unfold nearPrefixAtFirstCheck488
  have hChoices : nearPrefixSecondChoices488 57541523965341613 25364273089539473407 648147725985517666303 = [842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01176_488,
      near_prefix_0_numeric_01177_488,
      near_prefix_0_numeric_01178_488,
      near_prefix_0_numeric_01179_488,
      near_prefix_0_numeric_01180_488,
      near_prefix_0_numeric_01181_488, trivial⟩

theorem near_prefix_0_join_00085_488 : nearPrefixProfileCheck488 57541523965341613 25364273089539473407  = true := by
  unfold nearPrefixProfileCheck488
  have hChoices : nearPrefixFirstChoices488 57541523965341613 25364273089539473407  = [111400390403704158943, 117845041088275939327, 177917354031751407391, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 421232720687428272127, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00002_488,
      near_prefix_0_join_00015_488,
      near_prefix_0_join_00026_488,
      near_prefix_0_join_00046_488,
      near_prefix_0_join_00058_488,
      near_prefix_0_join_00063_488,
      near_prefix_0_join_00074_488,
      near_prefix_0_join_00078_488,
      near_prefix_0_join_00080_488,
      near_prefix_0_join_00081_488,
      near_prefix_0_join_00082_488,
      near_prefix_0_join_00083_488,
      near_prefix_0_join_00084_488,
      near_prefix_0_numeric_01182_488,
      near_prefix_0_numeric_01183_488,
      near_prefix_0_numeric_01184_488,
      near_prefix_0_numeric_01185_488,
      near_prefix_0_numeric_01186_488,
      near_prefix_0_numeric_01187_488, trivial⟩

#print axioms near_prefix_0_join_00085_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
