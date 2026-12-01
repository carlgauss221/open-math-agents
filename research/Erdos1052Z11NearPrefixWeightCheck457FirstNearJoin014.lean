import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin013
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0194
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0195
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0198
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0199
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0200
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0201
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0202
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0203
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0204
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0205
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0206
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0207
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0208
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0209
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0210
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0211
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0212
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0213
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0214
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0215
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0216

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_join_00070_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 = [1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151, 9803234355525965987071, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00068_457,
      near_prefix_0_numeric_01268_457,
      near_prefix_0_numeric_01269_457,
      near_prefix_0_join_00069_457,
      near_prefix_0_numeric_01295_457,
      near_prefix_0_numeric_01296_457,
      near_prefix_0_numeric_01297_457,
      near_prefix_0_numeric_01298_457,
      near_prefix_0_numeric_01299_457,
      near_prefix_0_numeric_01300_457,
      near_prefix_0_numeric_01301_457,
      near_prefix_0_numeric_01302_457,
      near_prefix_0_numeric_01303_457,
      near_prefix_0_numeric_01304_457,
      near_prefix_0_numeric_01305_457,
      near_prefix_0_numeric_01306_457,
      near_prefix_0_numeric_01307_457,
      near_prefix_0_numeric_01308_457, trivial⟩

theorem near_prefix_0_join_00071_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 842465452428012702013 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 842465452428012702013 = [921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01309_457,
      near_prefix_0_numeric_01310_457,
      near_prefix_0_numeric_01311_457,
      near_prefix_0_numeric_01312_457,
      near_prefix_0_numeric_01313_457,
      near_prefix_0_numeric_01314_457,
      near_prefix_0_numeric_01315_457,
      near_prefix_0_numeric_01316_457,
      near_prefix_0_numeric_01317_457,
      near_prefix_0_numeric_01318_457,
      near_prefix_0_numeric_01319_457,
      near_prefix_0_numeric_01320_457,
      near_prefix_0_numeric_01321_457,
      near_prefix_0_numeric_01322_457,
      near_prefix_0_numeric_01323_457,
      near_prefix_0_numeric_01324_457,
      near_prefix_0_numeric_01325_457, trivial⟩

theorem near_prefix_0_join_00072_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 921302829984080986111 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 921302829984080986111 = [935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01326_457,
      near_prefix_0_numeric_01327_457,
      near_prefix_0_numeric_01328_457,
      near_prefix_0_numeric_01329_457,
      near_prefix_0_numeric_01330_457,
      near_prefix_0_numeric_01331_457,
      near_prefix_0_numeric_01332_457,
      near_prefix_0_numeric_01333_457,
      near_prefix_0_numeric_01334_457,
      near_prefix_0_numeric_01335_457,
      near_prefix_0_numeric_01336_457,
      near_prefix_0_numeric_01337_457,
      near_prefix_0_numeric_01338_457,
      near_prefix_0_numeric_01339_457, trivial⟩

theorem near_prefix_0_join_00073_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 935394667426513682431 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 935394667426513682431 = [942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01340_457,
      near_prefix_0_numeric_01341_457,
      near_prefix_0_numeric_01342_457,
      near_prefix_0_numeric_01343_457,
      near_prefix_0_numeric_01344_457,
      near_prefix_0_numeric_01345_457,
      near_prefix_0_numeric_01346_457,
      near_prefix_0_numeric_01347_457,
      near_prefix_0_numeric_01348_457,
      near_prefix_0_numeric_01349_457,
      near_prefix_0_numeric_01350_457,
      near_prefix_0_numeric_01351_457,
      near_prefix_0_numeric_01352_457,
      near_prefix_0_numeric_01353_457, trivial⟩

theorem near_prefix_0_join_00074_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 = [1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01354_457,
      near_prefix_0_numeric_01355_457,
      near_prefix_0_numeric_01356_457,
      near_prefix_0_numeric_01357_457,
      near_prefix_0_numeric_01358_457,
      near_prefix_0_numeric_01359_457,
      near_prefix_0_numeric_01360_457,
      near_prefix_0_numeric_01361_457,
      near_prefix_0_numeric_01362_457,
      near_prefix_0_numeric_01363_457,
      near_prefix_0_numeric_01364_457,
      near_prefix_0_numeric_01365_457,
      near_prefix_0_numeric_01366_457, trivial⟩

#print axioms near_prefix_0_join_00074_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
