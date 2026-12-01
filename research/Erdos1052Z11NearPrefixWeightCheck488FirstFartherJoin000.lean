import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0000
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0001
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0002
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0003
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0004
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0005
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0006
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0007
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0008
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0009
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0010
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0011
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0012
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0013
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0014
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0015
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0016
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0017
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0018
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0019
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0020
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0021
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0022
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0023
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0024
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0025
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0026
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0027
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0028
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0029
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0030
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0031
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0032
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0033
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0034
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0035
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0036
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0037
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0038
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0039
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0040
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0041
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0042
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0043
import Erdos1052Z11NearPrefixWeightCheck488FirstFartherPage0044

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_join_00000_488 : nearPrefixAtSecondCheck488 57541523965341613 40509232342592651263 62331255119565671263 177917354031751407391 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 62331255119565671263 177917354031751407391 = [487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00000_488,
      near_prefix_1_numeric_00001_488,
      near_prefix_1_numeric_00002_488,
      near_prefix_1_numeric_00003_488,
      near_prefix_1_numeric_00004_488,
      near_prefix_1_numeric_00005_488,
      near_prefix_1_numeric_00006_488,
      near_prefix_1_numeric_00007_488,
      near_prefix_1_numeric_00008_488,
      near_prefix_1_numeric_00009_488,
      near_prefix_1_numeric_00010_488,
      near_prefix_1_numeric_00011_488,
      near_prefix_1_numeric_00012_488,
      near_prefix_1_numeric_00013_488,
      near_prefix_1_numeric_00014_488,
      near_prefix_1_numeric_00015_488,
      near_prefix_1_numeric_00016_488,
      near_prefix_1_numeric_00017_488, trivial⟩

theorem near_prefix_1_join_00001_488 : nearPrefixAtSecondCheck488 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 = [314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00018_488,
      near_prefix_1_numeric_00019_488,
      near_prefix_1_numeric_00020_488,
      near_prefix_1_numeric_00021_488,
      near_prefix_1_numeric_00022_488,
      near_prefix_1_numeric_00023_488,
      near_prefix_1_numeric_00024_488,
      near_prefix_1_numeric_00025_488,
      near_prefix_1_numeric_00026_488,
      near_prefix_1_numeric_00027_488,
      near_prefix_1_numeric_00028_488,
      near_prefix_1_numeric_00029_488,
      near_prefix_1_numeric_00030_488,
      near_prefix_1_numeric_00031_488,
      near_prefix_1_numeric_00032_488,
      near_prefix_1_numeric_00033_488,
      near_prefix_1_numeric_00034_488,
      near_prefix_1_numeric_00035_488,
      near_prefix_1_numeric_00036_488,
      near_prefix_1_numeric_00037_488,
      near_prefix_1_numeric_00038_488, trivial⟩

theorem near_prefix_1_join_00002_488 : nearPrefixAtSecondCheck488 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 = [342821937246779184127, 383634630657928331263, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00039_488,
      near_prefix_1_numeric_00040_488,
      near_prefix_1_numeric_00041_488,
      near_prefix_1_numeric_00042_488,
      near_prefix_1_numeric_00043_488,
      near_prefix_1_numeric_00044_488,
      near_prefix_1_numeric_00045_488,
      near_prefix_1_numeric_00046_488,
      near_prefix_1_numeric_00047_488,
      near_prefix_1_numeric_00048_488,
      near_prefix_1_numeric_00049_488,
      near_prefix_1_numeric_00050_488,
      near_prefix_1_numeric_00051_488,
      near_prefix_1_numeric_00052_488,
      near_prefix_1_numeric_00053_488, trivial⟩

theorem near_prefix_1_join_00003_488 : nearPrefixAtSecondCheck488 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 = [383634630657928331263, 487300670404803166207, 498650091216252698623, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00054_488,
      near_prefix_1_numeric_00055_488,
      near_prefix_1_numeric_00056_488,
      near_prefix_1_numeric_00057_488,
      near_prefix_1_numeric_00058_488,
      near_prefix_1_numeric_00059_488,
      near_prefix_1_numeric_00060_488,
      near_prefix_1_numeric_00061_488,
      near_prefix_1_numeric_00062_488,
      near_prefix_1_numeric_00063_488,
      near_prefix_1_numeric_00064_488,
      near_prefix_1_numeric_00065_488,
      near_prefix_1_numeric_00066_488,
      near_prefix_1_numeric_00067_488, trivial⟩

theorem near_prefix_1_join_00004_488 : nearPrefixAtSecondCheck488 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 = [487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00068_488,
      near_prefix_1_numeric_00069_488,
      near_prefix_1_numeric_00070_488,
      near_prefix_1_numeric_00071_488,
      near_prefix_1_numeric_00072_488,
      near_prefix_1_numeric_00073_488,
      near_prefix_1_numeric_00074_488,
      near_prefix_1_numeric_00075_488,
      near_prefix_1_numeric_00076_488,
      near_prefix_1_numeric_00077_488,
      near_prefix_1_numeric_00078_488,
      near_prefix_1_numeric_00079_488,
      near_prefix_1_numeric_00080_488,
      near_prefix_1_numeric_00081_488, trivial⟩

theorem near_prefix_1_join_00005_488 : nearPrefixAtSecondCheck488 57541523965341613 40509232342592651263 62331255119565671263 487300670404803166207 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 62331255119565671263 487300670404803166207 = [498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00082_488,
      near_prefix_1_numeric_00083_488,
      near_prefix_1_numeric_00084_488,
      near_prefix_1_numeric_00085_488,
      near_prefix_1_numeric_00086_488,
      near_prefix_1_numeric_00087_488,
      near_prefix_1_numeric_00088_488,
      near_prefix_1_numeric_00089_488,
      near_prefix_1_numeric_00090_488,
      near_prefix_1_numeric_00091_488,
      near_prefix_1_numeric_00092_488,
      near_prefix_1_numeric_00093_488, trivial⟩

theorem near_prefix_1_join_00006_488 : nearPrefixAtFirstCheck488 57541523965341613 40509232342592651263 62331255119565671263 = true := by
  unfold nearPrefixAtFirstCheck488
  have hChoices : nearPrefixSecondChoices488 57541523965341613 40509232342592651263 62331255119565671263 = [177917354031751407391, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1371287748987116736511] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_join_00000_488,
      near_prefix_1_join_00001_488,
      near_prefix_1_join_00002_488,
      near_prefix_1_join_00003_488,
      near_prefix_1_join_00004_488,
      near_prefix_1_join_00005_488,
      near_prefix_1_numeric_00094_488,
      near_prefix_1_numeric_00095_488,
      near_prefix_1_numeric_00096_488,
      near_prefix_1_numeric_00097_488,
      near_prefix_1_numeric_00098_488,
      near_prefix_1_numeric_00099_488,
      near_prefix_1_numeric_00100_488,
      near_prefix_1_numeric_00101_488,
      near_prefix_1_numeric_00102_488, trivial⟩

theorem near_prefix_1_join_00007_488 : nearPrefixAtSecondCheck488 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 = [1197513616878056488663, 1360574061077725959937, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 5185181805469602894847, 6493253910922105192447, 6586324892829310687651, 7542082625862726303871, 8439961874473915773151, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00104_488,
      near_prefix_1_numeric_00105_488,
      near_prefix_1_numeric_00106_488,
      near_prefix_1_numeric_00107_488,
      near_prefix_1_numeric_00108_488,
      near_prefix_1_numeric_00109_488,
      near_prefix_1_numeric_00110_488,
      near_prefix_1_numeric_00111_488,
      near_prefix_1_numeric_00112_488,
      near_prefix_1_numeric_00113_488,
      near_prefix_1_numeric_00114_488,
      near_prefix_1_numeric_00115_488,
      near_prefix_1_numeric_00116_488,
      near_prefix_1_numeric_00117_488,
      near_prefix_1_numeric_00118_488,
      near_prefix_1_numeric_00119_488,
      near_prefix_1_numeric_00120_488,
      near_prefix_1_numeric_00121_488, trivial⟩

theorem near_prefix_1_join_00008_488 : nearPrefixAtSecondCheck488 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 = [842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1360574061077725959937, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 5185181805469602894847, 6493253910922105192447, 6586324892829310687651, 7542082625862726303871] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00122_488,
      near_prefix_1_numeric_00123_488,
      near_prefix_1_numeric_00124_488,
      near_prefix_1_numeric_00125_488,
      near_prefix_1_numeric_00126_488,
      near_prefix_1_numeric_00127_488,
      near_prefix_1_numeric_00128_488,
      near_prefix_1_numeric_00129_488,
      near_prefix_1_numeric_00130_488,
      near_prefix_1_numeric_00131_488,
      near_prefix_1_numeric_00132_488,
      near_prefix_1_numeric_00133_488,
      near_prefix_1_numeric_00134_488,
      near_prefix_1_numeric_00135_488,
      near_prefix_1_numeric_00136_488,
      near_prefix_1_numeric_00137_488,
      near_prefix_1_numeric_00138_488,
      near_prefix_1_numeric_00139_488,
      near_prefix_1_numeric_00140_488, trivial⟩

theorem near_prefix_1_join_00009_488 : nearPrefixAtSecondCheck488 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 = [342821937246779184127, 383634630657928331263, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1360574061077725959937, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2450808588881491496767] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00141_488,
      near_prefix_1_numeric_00142_488,
      near_prefix_1_numeric_00143_488,
      near_prefix_1_numeric_00144_488,
      near_prefix_1_numeric_00145_488,
      near_prefix_1_numeric_00146_488,
      near_prefix_1_numeric_00147_488,
      near_prefix_1_numeric_00148_488,
      near_prefix_1_numeric_00149_488,
      near_prefix_1_numeric_00150_488,
      near_prefix_1_numeric_00151_488,
      near_prefix_1_numeric_00152_488,
      near_prefix_1_numeric_00153_488,
      near_prefix_1_numeric_00154_488,
      near_prefix_1_numeric_00155_488,
      near_prefix_1_numeric_00156_488,
      near_prefix_1_numeric_00157_488,
      near_prefix_1_numeric_00158_488, trivial⟩

theorem near_prefix_1_join_00010_488 : nearPrefixAtSecondCheck488 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 = [222800780807521697791, 342821937246779184127, 383634630657928331263, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00159_488,
      near_prefix_1_numeric_00160_488,
      near_prefix_1_numeric_00161_488,
      near_prefix_1_numeric_00162_488,
      near_prefix_1_numeric_00163_488,
      near_prefix_1_numeric_00164_488,
      near_prefix_1_numeric_00165_488,
      near_prefix_1_numeric_00166_488,
      near_prefix_1_numeric_00167_488,
      near_prefix_1_numeric_00168_488,
      near_prefix_1_numeric_00169_488,
      near_prefix_1_numeric_00170_488,
      near_prefix_1_numeric_00171_488,
      near_prefix_1_numeric_00172_488,
      near_prefix_1_numeric_00173_488, trivial⟩

theorem near_prefix_1_join_00011_488 : nearPrefixAtThirdCheck488 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 = true := by
  unfold nearPrefixAtThirdCheck488
  have hChoices : nearPrefixFourthChoices488 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 = [487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1360574061077725959937, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00175_488,
      near_prefix_1_numeric_00176_488,
      near_prefix_1_numeric_00177_488,
      near_prefix_1_numeric_00178_488,
      near_prefix_1_numeric_00179_488,
      near_prefix_1_numeric_00180_488,
      near_prefix_1_numeric_00181_488,
      near_prefix_1_numeric_00182_488,
      near_prefix_1_numeric_00183_488,
      near_prefix_1_numeric_00184_488,
      near_prefix_1_numeric_00185_488,
      near_prefix_1_numeric_00186_488,
      near_prefix_1_numeric_00187_488,
      near_prefix_1_numeric_00188_488,
      near_prefix_1_numeric_00189_488,
      near_prefix_1_numeric_00190_488,
      near_prefix_1_numeric_00191_488,
      near_prefix_1_numeric_00192_488, trivial⟩

theorem near_prefix_1_join_00012_488 : nearPrefixAtSecondCheck488 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 = [342821937246779184127, 383634630657928331263, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1360574061077725959937, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00174_488,
      near_prefix_1_join_00011_488,
      near_prefix_1_numeric_00193_488,
      near_prefix_1_numeric_00194_488,
      near_prefix_1_numeric_00195_488,
      near_prefix_1_numeric_00196_488,
      near_prefix_1_numeric_00197_488,
      near_prefix_1_numeric_00198_488,
      near_prefix_1_numeric_00199_488,
      near_prefix_1_numeric_00200_488,
      near_prefix_1_numeric_00201_488,
      near_prefix_1_numeric_00202_488,
      near_prefix_1_numeric_00203_488,
      near_prefix_1_numeric_00204_488,
      near_prefix_1_numeric_00205_488,
      near_prefix_1_numeric_00206_488,
      near_prefix_1_numeric_00207_488, trivial⟩

theorem near_prefix_1_join_00013_488 : nearPrefixAtSecondCheck488 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 = [383634630657928331263, 487300670404803166207, 498650091216252698623, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1360574061077725959937, 1534538522631621049663] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00208_488,
      near_prefix_1_numeric_00209_488,
      near_prefix_1_numeric_00210_488,
      near_prefix_1_numeric_00211_488,
      near_prefix_1_numeric_00212_488,
      near_prefix_1_numeric_00213_488,
      near_prefix_1_numeric_00214_488,
      near_prefix_1_numeric_00215_488,
      near_prefix_1_numeric_00216_488,
      near_prefix_1_numeric_00217_488,
      near_prefix_1_numeric_00218_488,
      near_prefix_1_numeric_00219_488, trivial⟩

theorem near_prefix_1_join_00014_488 : nearPrefixAtSecondCheck488 57541523965341613 40509232342592651263 70243201813508792023 383634630657928331263 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 70243201813508792023 383634630657928331263 = [487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1360574061077725959937, 1371287748987116736511] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00220_488,
      near_prefix_1_numeric_00221_488,
      near_prefix_1_numeric_00222_488,
      near_prefix_1_numeric_00223_488,
      near_prefix_1_numeric_00224_488,
      near_prefix_1_numeric_00225_488,
      near_prefix_1_numeric_00226_488,
      near_prefix_1_numeric_00227_488,
      near_prefix_1_numeric_00228_488,
      near_prefix_1_numeric_00229_488,
      near_prefix_1_numeric_00230_488,
      near_prefix_1_numeric_00231_488, trivial⟩

theorem near_prefix_1_join_00015_488 : nearPrefixAtFirstCheck488 57541523965341613 40509232342592651263 70243201813508792023 = true := by
  unfold nearPrefixAtFirstCheck488
  have hChoices : nearPrefixSecondChoices488 57541523965341613 40509232342592651263 70243201813508792023 = [104485412229994807747, 111400390403704158943, 117845041088275939327, 177917354031751407391, 202913604079687311403, 222800780807521697791, 342821937246779184127, 383634630657928331263, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00103_488,
      near_prefix_1_join_00007_488,
      near_prefix_1_join_00008_488,
      near_prefix_1_join_00009_488,
      near_prefix_1_join_00010_488,
      near_prefix_1_join_00012_488,
      near_prefix_1_join_00013_488,
      near_prefix_1_join_00014_488,
      near_prefix_1_numeric_00232_488,
      near_prefix_1_numeric_00233_488,
      near_prefix_1_numeric_00234_488,
      near_prefix_1_numeric_00235_488,
      near_prefix_1_numeric_00236_488,
      near_prefix_1_numeric_00237_488,
      near_prefix_1_numeric_00238_488,
      near_prefix_1_numeric_00239_488,
      near_prefix_1_numeric_00240_488,
      near_prefix_1_numeric_00241_488, trivial⟩

theorem near_prefix_1_join_00016_488 : nearPrefixAtSecondCheck488 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 = [487300670404803166207, 498650091216252698623, 527497616439822516223, 648147725985517666303, 842465452428012702013, 921302829984080986111, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2450808588881491496767, 3011361496229313396223, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00242_488,
      near_prefix_1_numeric_00243_488,
      near_prefix_1_numeric_00244_488,
      near_prefix_1_numeric_00245_488,
      near_prefix_1_numeric_00246_488,
      near_prefix_1_numeric_00247_488,
      near_prefix_1_numeric_00248_488,
      near_prefix_1_numeric_00249_488,
      near_prefix_1_numeric_00250_488,
      near_prefix_1_numeric_00251_488,
      near_prefix_1_numeric_00252_488,
      near_prefix_1_numeric_00253_488,
      near_prefix_1_numeric_00254_488,
      near_prefix_1_numeric_00255_488,
      near_prefix_1_numeric_00256_488,
      near_prefix_1_numeric_00257_488, trivial⟩

theorem near_prefix_1_join_00017_488 : nearPrefixAtSecondCheck488 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 = true := by
  unfold nearPrefixAtSecondCheck488
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 = [383634630657928331263, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00258_488,
      near_prefix_1_numeric_00259_488,
      near_prefix_1_numeric_00260_488,
      near_prefix_1_numeric_00261_488,
      near_prefix_1_numeric_00262_488,
      near_prefix_1_numeric_00263_488,
      near_prefix_1_numeric_00264_488,
      near_prefix_1_numeric_00265_488,
      near_prefix_1_numeric_00266_488,
      near_prefix_1_numeric_00267_488,
      near_prefix_1_numeric_00268_488,
      near_prefix_1_numeric_00269_488,
      near_prefix_1_numeric_00270_488,
      near_prefix_1_numeric_00271_488,
      near_prefix_1_numeric_00272_488,
      near_prefix_1_numeric_00273_488,
      near_prefix_1_numeric_00274_488, trivial⟩

#print axioms near_prefix_1_join_00017_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
