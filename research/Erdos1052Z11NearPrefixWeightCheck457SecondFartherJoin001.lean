import Erdos1052Z11NearPrefixWeightCheck457SecondFartherJoin000
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0012
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0013
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0014
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0015
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0016
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0017
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0018
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0019
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0020
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0021
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0022

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_3_join_00005_457 : nearPrefixAtSecondCheck457 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 = [383634630657928331263, 487300670404803166207, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00071_457,
      near_prefix_3_numeric_00072_457,
      near_prefix_3_numeric_00073_457,
      near_prefix_3_numeric_00074_457,
      near_prefix_3_numeric_00075_457,
      near_prefix_3_numeric_00076_457,
      near_prefix_3_numeric_00077_457,
      near_prefix_3_numeric_00078_457,
      near_prefix_3_numeric_00079_457,
      near_prefix_3_numeric_00080_457,
      near_prefix_3_numeric_00081_457,
      near_prefix_3_numeric_00082_457,
      near_prefix_3_numeric_00083_457, trivial⟩

theorem near_prefix_3_join_00006_457 : nearPrefixAtThirdCheck457 57541523968855453 40509232342592651263 62331255119565671263 383634630657928331263 487300670404803166207 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 40509232342592651263 62331255119565671263 383634630657928331263 487300670404803166207 = [527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2721148123422585257983] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00084_457,
      near_prefix_3_numeric_00085_457,
      near_prefix_3_numeric_00086_457,
      near_prefix_3_numeric_00087_457,
      near_prefix_3_numeric_00088_457,
      near_prefix_3_numeric_00089_457,
      near_prefix_3_numeric_00090_457,
      near_prefix_3_numeric_00091_457,
      near_prefix_3_numeric_00092_457,
      near_prefix_3_numeric_00093_457,
      near_prefix_3_numeric_00094_457,
      near_prefix_3_numeric_00095_457,
      near_prefix_3_numeric_00096_457, trivial⟩

theorem near_prefix_3_join_00007_457 : nearPrefixAtSecondCheck457 57541523968855453 40509232342592651263 62331255119565671263 383634630657928331263 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 40509232342592651263 62331255119565671263 383634630657928331263 = [487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_join_00006_457,
      near_prefix_3_numeric_00097_457,
      near_prefix_3_numeric_00098_457,
      near_prefix_3_numeric_00099_457,
      near_prefix_3_numeric_00100_457,
      near_prefix_3_numeric_00101_457,
      near_prefix_3_numeric_00102_457,
      near_prefix_3_numeric_00103_457,
      near_prefix_3_numeric_00104_457,
      near_prefix_3_numeric_00105_457,
      near_prefix_3_numeric_00106_457,
      near_prefix_3_numeric_00107_457,
      near_prefix_3_numeric_00108_457, trivial⟩

theorem near_prefix_3_join_00008_457 : nearPrefixAtFirstCheck457 57541523968855453 40509232342592651263 62331255119565671263 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523968855453 40509232342592651263 62331255119565671263 = [177917354031751407391, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1371287748987116736511] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_join_00000_457,
      near_prefix_3_join_00002_457,
      near_prefix_3_join_00004_457,
      near_prefix_3_join_00005_457,
      near_prefix_3_join_00007_457,
      near_prefix_3_numeric_00109_457,
      near_prefix_3_numeric_00110_457,
      near_prefix_3_numeric_00111_457,
      near_prefix_3_numeric_00112_457,
      near_prefix_3_numeric_00113_457,
      near_prefix_3_numeric_00114_457,
      near_prefix_3_numeric_00115_457,
      near_prefix_3_numeric_00116_457,
      near_prefix_3_numeric_00117_457, trivial⟩

theorem near_prefix_3_join_00009_457 : nearPrefixAtSecondCheck457 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 = [3011361496229313396223, 4633559988187553595391, 5185181805469602894847, 6493253910922105192447, 7542082625862726303871, 8439961874473915773151, 9803234355530954362111, 10953302443211727306751, 10970302006087645134847, 17856397159012483403551, 18505519322966204489971, 19606468684492554823507, 27869410607018449829887, 28518499930082815921663] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00118_457,
      near_prefix_3_numeric_00119_457,
      near_prefix_3_numeric_00120_457,
      near_prefix_3_numeric_00121_457,
      near_prefix_3_numeric_00122_457,
      near_prefix_3_numeric_00123_457,
      near_prefix_3_numeric_00124_457,
      near_prefix_3_numeric_00125_457,
      near_prefix_3_numeric_00126_457,
      near_prefix_3_numeric_00127_457,
      near_prefix_3_numeric_00128_457,
      near_prefix_3_numeric_00129_457,
      near_prefix_3_numeric_00130_457,
      near_prefix_3_numeric_00131_457, trivial⟩

#print axioms near_prefix_3_join_00009_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
