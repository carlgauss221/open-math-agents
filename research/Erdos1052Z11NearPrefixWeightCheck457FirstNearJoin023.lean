import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin022
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0324
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0325
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0326
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0327
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0328
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0329
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0330
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0331
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0332
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0333
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0334
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0335
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0337
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0338

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_join_00115_457 : nearPrefixAtFirstCheck457 57541523965341613 25364273089539473407 342821937246779184127 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523965341613 25364273089539473407 342821937246779184127 = [383634630657928331263, 421232720687428272127, 487300670404803166207, 498650091216252698623, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00111_457,
      near_prefix_0_join_00112_457,
      near_prefix_0_join_00113_457,
      near_prefix_0_join_00114_457,
      near_prefix_0_numeric_01964_457,
      near_prefix_0_numeric_01965_457,
      near_prefix_0_numeric_01966_457,
      near_prefix_0_numeric_01967_457,
      near_prefix_0_numeric_01968_457,
      near_prefix_0_numeric_01969_457,
      near_prefix_0_numeric_01970_457,
      near_prefix_0_numeric_01971_457,
      near_prefix_0_numeric_01972_457,
      near_prefix_0_numeric_01973_457,
      near_prefix_0_numeric_01974_457, trivial⟩

theorem near_prefix_0_join_00116_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 = [498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01975_457,
      near_prefix_0_numeric_01976_457,
      near_prefix_0_numeric_01977_457,
      near_prefix_0_numeric_01978_457,
      near_prefix_0_numeric_01979_457,
      near_prefix_0_numeric_01980_457,
      near_prefix_0_numeric_01981_457,
      near_prefix_0_numeric_01982_457,
      near_prefix_0_numeric_01983_457,
      near_prefix_0_numeric_01984_457,
      near_prefix_0_numeric_01985_457,
      near_prefix_0_numeric_01986_457,
      near_prefix_0_numeric_01987_457,
      near_prefix_0_numeric_01988_457,
      near_prefix_0_numeric_01989_457,
      near_prefix_0_numeric_01990_457, trivial⟩

theorem near_prefix_0_join_00117_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 498650091216252698623 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 498650091216252698623 = [527497616439822516223, 574669824898593973831, 648147725985517666303, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01991_457,
      near_prefix_0_numeric_01992_457,
      near_prefix_0_numeric_01993_457,
      near_prefix_0_numeric_01994_457,
      near_prefix_0_numeric_01995_457,
      near_prefix_0_numeric_01996_457,
      near_prefix_0_numeric_01997_457,
      near_prefix_0_numeric_01998_457,
      near_prefix_0_numeric_01999_457,
      near_prefix_0_numeric_02000_457,
      near_prefix_0_numeric_02001_457,
      near_prefix_0_numeric_02002_457,
      near_prefix_0_numeric_02003_457,
      near_prefix_0_numeric_02004_457,
      near_prefix_0_numeric_02005_457, trivial⟩

theorem near_prefix_0_join_00118_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 = [574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_02006_457,
      near_prefix_0_numeric_02007_457,
      near_prefix_0_numeric_02008_457,
      near_prefix_0_numeric_02009_457,
      near_prefix_0_numeric_02010_457,
      near_prefix_0_numeric_02011_457,
      near_prefix_0_numeric_02012_457,
      near_prefix_0_numeric_02013_457,
      near_prefix_0_numeric_02014_457,
      near_prefix_0_numeric_02015_457,
      near_prefix_0_numeric_02016_457,
      near_prefix_0_numeric_02017_457,
      near_prefix_0_numeric_02018_457,
      near_prefix_0_numeric_02019_457,
      near_prefix_0_numeric_02020_457, trivial⟩

theorem near_prefix_0_join_00119_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 648147725985517666303 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 648147725985517666303 = [842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_02022_457,
      near_prefix_0_numeric_02023_457,
      near_prefix_0_numeric_02024_457,
      near_prefix_0_numeric_02025_457,
      near_prefix_0_numeric_02026_457,
      near_prefix_0_numeric_02027_457,
      near_prefix_0_numeric_02028_457,
      near_prefix_0_numeric_02029_457,
      near_prefix_0_numeric_02030_457,
      near_prefix_0_numeric_02031_457,
      near_prefix_0_numeric_02032_457,
      near_prefix_0_numeric_02033_457,
      near_prefix_0_numeric_02034_457,
      near_prefix_0_numeric_02035_457, trivial⟩

#print axioms near_prefix_0_join_00119_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
