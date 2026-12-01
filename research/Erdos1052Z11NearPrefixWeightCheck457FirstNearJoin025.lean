import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin024
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0350
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0351
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0352
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0353
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0354
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0355
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0356
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0357
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0358
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0359
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0360
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0361
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0362

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_join_00125_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 = [527497616439822516223, 574669824898593973831, 648147725985517666303, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00124_457,
      near_prefix_0_numeric_02102_457,
      near_prefix_0_numeric_02103_457,
      near_prefix_0_numeric_02104_457,
      near_prefix_0_numeric_02105_457,
      near_prefix_0_numeric_02106_457,
      near_prefix_0_numeric_02107_457,
      near_prefix_0_numeric_02108_457,
      near_prefix_0_numeric_02109_457,
      near_prefix_0_numeric_02110_457,
      near_prefix_0_numeric_02111_457,
      near_prefix_0_numeric_02112_457,
      near_prefix_0_numeric_02113_457,
      near_prefix_0_numeric_02114_457, trivial⟩

theorem near_prefix_0_join_00126_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 = [574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_02115_457,
      near_prefix_0_numeric_02116_457,
      near_prefix_0_numeric_02117_457,
      near_prefix_0_numeric_02118_457,
      near_prefix_0_numeric_02119_457,
      near_prefix_0_numeric_02120_457,
      near_prefix_0_numeric_02121_457,
      near_prefix_0_numeric_02122_457,
      near_prefix_0_numeric_02123_457,
      near_prefix_0_numeric_02124_457,
      near_prefix_0_numeric_02125_457,
      near_prefix_0_numeric_02126_457,
      near_prefix_0_numeric_02127_457, trivial⟩

theorem near_prefix_0_join_00127_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 383634630657928331263 574669824898593973831 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 383634630657928331263 574669824898593973831 = [648147725985517666303, 842465452428012702013, 921302829984080986111, 942757631008264484863, 1149339649797187947661, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_02128_457,
      near_prefix_0_numeric_02129_457,
      near_prefix_0_numeric_02130_457,
      near_prefix_0_numeric_02131_457,
      near_prefix_0_numeric_02132_457,
      near_prefix_0_numeric_02133_457,
      near_prefix_0_numeric_02134_457,
      near_prefix_0_numeric_02135_457,
      near_prefix_0_numeric_02136_457,
      near_prefix_0_numeric_02137_457,
      near_prefix_0_numeric_02138_457,
      near_prefix_0_numeric_02139_457, trivial⟩

theorem near_prefix_0_join_00128_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 383634630657928331263 648147725985517666303 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 383634630657928331263 648147725985517666303 = [842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_02140_457,
      near_prefix_0_numeric_02141_457,
      near_prefix_0_numeric_02142_457,
      near_prefix_0_numeric_02143_457,
      near_prefix_0_numeric_02144_457,
      near_prefix_0_numeric_02145_457,
      near_prefix_0_numeric_02146_457,
      near_prefix_0_numeric_02147_457,
      near_prefix_0_numeric_02148_457,
      near_prefix_0_numeric_02149_457,
      near_prefix_0_numeric_02150_457, trivial⟩

theorem near_prefix_0_join_00129_457 : nearPrefixAtFirstCheck457 57541523965341613 25364273089539473407 383634630657928331263 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523965341613 25364273089539473407 383634630657928331263 = [421232720687428272127, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00120_457,
      near_prefix_0_join_00123_457,
      near_prefix_0_join_00125_457,
      near_prefix_0_join_00126_457,
      near_prefix_0_join_00127_457,
      near_prefix_0_join_00128_457,
      near_prefix_0_numeric_02151_457,
      near_prefix_0_numeric_02152_457,
      near_prefix_0_numeric_02153_457,
      near_prefix_0_numeric_02154_457,
      near_prefix_0_numeric_02155_457,
      near_prefix_0_numeric_02156_457,
      near_prefix_0_numeric_02157_457,
      near_prefix_0_numeric_02158_457,
      near_prefix_0_numeric_02159_457,
      near_prefix_0_numeric_02160_457, trivial⟩

#print axioms near_prefix_0_join_00129_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
