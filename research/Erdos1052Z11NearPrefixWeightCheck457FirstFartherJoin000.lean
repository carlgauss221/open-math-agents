import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0000
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0001
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0002
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0003
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0004
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0005
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0006
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0007
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0008
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0009
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0010
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0011
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0012
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0013
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0014

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_join_00000_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 62331255119565671263 177917354031751407391 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 62331255119565671263 177917354031751407391 = [487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00000_457,
      near_prefix_1_numeric_00001_457,
      near_prefix_1_numeric_00002_457,
      near_prefix_1_numeric_00003_457,
      near_prefix_1_numeric_00004_457,
      near_prefix_1_numeric_00005_457,
      near_prefix_1_numeric_00006_457,
      near_prefix_1_numeric_00007_457,
      near_prefix_1_numeric_00008_457,
      near_prefix_1_numeric_00009_457,
      near_prefix_1_numeric_00010_457,
      near_prefix_1_numeric_00011_457,
      near_prefix_1_numeric_00012_457,
      near_prefix_1_numeric_00013_457,
      near_prefix_1_numeric_00014_457,
      near_prefix_1_numeric_00015_457,
      near_prefix_1_numeric_00016_457,
      near_prefix_1_numeric_00017_457, trivial⟩

theorem near_prefix_1_join_00001_457 : nearPrefixAtThirdCheck457 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 = [1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4633559988187553595391, 8439961874473915773151] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00020_457,
      near_prefix_1_numeric_00021_457,
      near_prefix_1_numeric_00022_457,
      near_prefix_1_numeric_00023_457,
      near_prefix_1_numeric_00024_457,
      near_prefix_1_numeric_00025_457,
      near_prefix_1_numeric_00026_457,
      near_prefix_1_numeric_00027_457,
      near_prefix_1_numeric_00028_457,
      near_prefix_1_numeric_00029_457,
      near_prefix_1_numeric_00030_457, trivial⟩

theorem near_prefix_1_join_00002_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 = [314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00018_457,
      near_prefix_1_numeric_00019_457,
      near_prefix_1_join_00001_457,
      near_prefix_1_numeric_00031_457,
      near_prefix_1_numeric_00032_457,
      near_prefix_1_numeric_00033_457,
      near_prefix_1_numeric_00034_457,
      near_prefix_1_numeric_00035_457,
      near_prefix_1_numeric_00036_457,
      near_prefix_1_numeric_00037_457,
      near_prefix_1_numeric_00038_457,
      near_prefix_1_numeric_00039_457,
      near_prefix_1_numeric_00040_457,
      near_prefix_1_numeric_00041_457,
      near_prefix_1_numeric_00042_457,
      near_prefix_1_numeric_00043_457,
      near_prefix_1_numeric_00044_457,
      near_prefix_1_numeric_00045_457,
      near_prefix_1_numeric_00046_457,
      near_prefix_1_numeric_00047_457,
      near_prefix_1_numeric_00048_457, trivial⟩

theorem near_prefix_1_join_00003_457 : nearPrefixAtThirdCheck457 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 383634630657928331263 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 383634630657928331263 = [487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00050_457,
      near_prefix_1_numeric_00051_457,
      near_prefix_1_numeric_00052_457,
      near_prefix_1_numeric_00053_457,
      near_prefix_1_numeric_00054_457,
      near_prefix_1_numeric_00055_457,
      near_prefix_1_numeric_00056_457,
      near_prefix_1_numeric_00057_457,
      near_prefix_1_numeric_00058_457,
      near_prefix_1_numeric_00059_457,
      near_prefix_1_numeric_00060_457,
      near_prefix_1_numeric_00061_457,
      near_prefix_1_numeric_00062_457,
      near_prefix_1_numeric_00063_457,
      near_prefix_1_numeric_00064_457,
      near_prefix_1_numeric_00065_457, trivial⟩

theorem near_prefix_1_join_00004_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 = [342821937246779184127, 383634630657928331263, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00049_457,
      near_prefix_1_join_00003_457,
      near_prefix_1_numeric_00066_457,
      near_prefix_1_numeric_00067_457,
      near_prefix_1_numeric_00068_457,
      near_prefix_1_numeric_00069_457,
      near_prefix_1_numeric_00070_457,
      near_prefix_1_numeric_00071_457,
      near_prefix_1_numeric_00072_457,
      near_prefix_1_numeric_00073_457,
      near_prefix_1_numeric_00074_457,
      near_prefix_1_numeric_00075_457,
      near_prefix_1_numeric_00076_457,
      near_prefix_1_numeric_00077_457,
      near_prefix_1_numeric_00078_457, trivial⟩

#print axioms near_prefix_1_join_00004_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
