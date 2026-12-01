import Erdos1052Z11NearPrefixWeightCheck457FirstFartherJoin000
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0015
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0016
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0017
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0018
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0019
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0020
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0021
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0022
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0023
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0024
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0025
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0026
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0027

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_join_00005_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 = [383634630657928331263, 487300670404803166207, 498650091216252698623, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00079_457,
      near_prefix_1_numeric_00080_457,
      near_prefix_1_numeric_00081_457,
      near_prefix_1_numeric_00082_457,
      near_prefix_1_numeric_00083_457,
      near_prefix_1_numeric_00084_457,
      near_prefix_1_numeric_00085_457,
      near_prefix_1_numeric_00086_457,
      near_prefix_1_numeric_00087_457,
      near_prefix_1_numeric_00088_457,
      near_prefix_1_numeric_00089_457,
      near_prefix_1_numeric_00090_457,
      near_prefix_1_numeric_00091_457,
      near_prefix_1_numeric_00092_457, trivial⟩

theorem near_prefix_1_join_00006_457 : nearPrefixAtThirdCheck457 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 487300670404803166207 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 487300670404803166207 = [498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2450808588881491496767, 2721148123422585257983] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00093_457,
      near_prefix_1_numeric_00094_457,
      near_prefix_1_numeric_00095_457,
      near_prefix_1_numeric_00096_457,
      near_prefix_1_numeric_00097_457,
      near_prefix_1_numeric_00098_457,
      near_prefix_1_numeric_00099_457,
      near_prefix_1_numeric_00100_457,
      near_prefix_1_numeric_00101_457,
      near_prefix_1_numeric_00102_457,
      near_prefix_1_numeric_00103_457,
      near_prefix_1_numeric_00104_457,
      near_prefix_1_numeric_00105_457,
      near_prefix_1_numeric_00106_457,
      near_prefix_1_numeric_00107_457, trivial⟩

theorem near_prefix_1_join_00007_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 = [487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_join_00006_457,
      near_prefix_1_numeric_00108_457,
      near_prefix_1_numeric_00109_457,
      near_prefix_1_numeric_00110_457,
      near_prefix_1_numeric_00111_457,
      near_prefix_1_numeric_00112_457,
      near_prefix_1_numeric_00113_457,
      near_prefix_1_numeric_00114_457,
      near_prefix_1_numeric_00115_457,
      near_prefix_1_numeric_00116_457,
      near_prefix_1_numeric_00117_457,
      near_prefix_1_numeric_00118_457,
      near_prefix_1_numeric_00119_457,
      near_prefix_1_numeric_00120_457, trivial⟩

theorem near_prefix_1_join_00008_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 62331255119565671263 487300670404803166207 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 62331255119565671263 487300670404803166207 = [498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00121_457,
      near_prefix_1_numeric_00122_457,
      near_prefix_1_numeric_00123_457,
      near_prefix_1_numeric_00124_457,
      near_prefix_1_numeric_00125_457,
      near_prefix_1_numeric_00126_457,
      near_prefix_1_numeric_00127_457,
      near_prefix_1_numeric_00128_457,
      near_prefix_1_numeric_00129_457,
      near_prefix_1_numeric_00130_457,
      near_prefix_1_numeric_00131_457,
      near_prefix_1_numeric_00132_457, trivial⟩

theorem near_prefix_1_join_00009_457 : nearPrefixAtFirstCheck457 57541523965341613 40509232342592651263 62331255119565671263 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523965341613 40509232342592651263 62331255119565671263 = [177917354031751407391, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1371287748987116736511] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_join_00000_457,
      near_prefix_1_join_00002_457,
      near_prefix_1_join_00004_457,
      near_prefix_1_join_00005_457,
      near_prefix_1_join_00007_457,
      near_prefix_1_join_00008_457,
      near_prefix_1_numeric_00133_457,
      near_prefix_1_numeric_00134_457,
      near_prefix_1_numeric_00135_457,
      near_prefix_1_numeric_00136_457,
      near_prefix_1_numeric_00137_457,
      near_prefix_1_numeric_00138_457,
      near_prefix_1_numeric_00139_457,
      near_prefix_1_numeric_00140_457,
      near_prefix_1_numeric_00141_457, trivial⟩

#print axioms near_prefix_1_join_00009_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
