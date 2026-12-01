import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin006
import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin007
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0101
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0103
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0104
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0109
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0110
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0111
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0112
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0113
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0114
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0115
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0116
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0117
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0118
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0119
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0120
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0121
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0122
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0123
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0124
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0125

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_join_00040_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 = [842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00033_457,
      near_prefix_0_join_00034_457,
      near_prefix_0_join_00035_457,
      near_prefix_0_join_00036_457,
      near_prefix_0_numeric_00587_457,
      near_prefix_0_join_00037_457,
      near_prefix_0_numeric_00602_457,
      near_prefix_0_numeric_00603_457,
      near_prefix_0_join_00038_457,
      near_prefix_0_join_00039_457,
      near_prefix_0_numeric_00633_457,
      near_prefix_0_numeric_00634_457,
      near_prefix_0_numeric_00635_457,
      near_prefix_0_numeric_00636_457,
      near_prefix_0_numeric_00637_457,
      near_prefix_0_numeric_00638_457,
      near_prefix_0_numeric_00639_457,
      near_prefix_0_numeric_00640_457,
      near_prefix_0_numeric_00641_457, trivial⟩

theorem near_prefix_0_join_00041_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 = [842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00642_457,
      near_prefix_0_numeric_00643_457,
      near_prefix_0_numeric_00644_457,
      near_prefix_0_numeric_00645_457,
      near_prefix_0_numeric_00646_457,
      near_prefix_0_numeric_00647_457,
      near_prefix_0_numeric_00648_457,
      near_prefix_0_numeric_00649_457,
      near_prefix_0_numeric_00650_457,
      near_prefix_0_numeric_00651_457,
      near_prefix_0_numeric_00652_457,
      near_prefix_0_numeric_00653_457,
      near_prefix_0_numeric_00654_457,
      near_prefix_0_numeric_00655_457,
      near_prefix_0_numeric_00656_457,
      near_prefix_0_numeric_00657_457,
      near_prefix_0_numeric_00658_457, trivial⟩

theorem near_prefix_0_join_00042_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 = [574669824898593973831, 648147725985517666303, 842465452428012702013, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00659_457,
      near_prefix_0_numeric_00660_457,
      near_prefix_0_numeric_00661_457,
      near_prefix_0_numeric_00662_457,
      near_prefix_0_numeric_00663_457,
      near_prefix_0_numeric_00664_457,
      near_prefix_0_numeric_00665_457,
      near_prefix_0_numeric_00666_457,
      near_prefix_0_numeric_00667_457,
      near_prefix_0_numeric_00668_457,
      near_prefix_0_numeric_00669_457,
      near_prefix_0_numeric_00670_457,
      near_prefix_0_numeric_00671_457,
      near_prefix_0_numeric_00672_457,
      near_prefix_0_numeric_00673_457,
      near_prefix_0_numeric_00674_457,
      near_prefix_0_numeric_00675_457, trivial⟩

theorem near_prefix_0_join_00043_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 = [574669824898593973831, 648147725985517666303, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00676_457,
      near_prefix_0_numeric_00677_457,
      near_prefix_0_numeric_00678_457,
      near_prefix_0_numeric_00679_457,
      near_prefix_0_numeric_00680_457,
      near_prefix_0_numeric_00681_457,
      near_prefix_0_numeric_00682_457,
      near_prefix_0_numeric_00683_457,
      near_prefix_0_numeric_00684_457,
      near_prefix_0_numeric_00685_457,
      near_prefix_0_numeric_00686_457,
      near_prefix_0_numeric_00687_457,
      near_prefix_0_numeric_00688_457,
      near_prefix_0_numeric_00689_457,
      near_prefix_0_numeric_00690_457,
      near_prefix_0_numeric_00691_457,
      near_prefix_0_numeric_00692_457, trivial⟩

theorem near_prefix_0_join_00044_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 648147725985517666303 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 648147725985517666303 = [2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151, 9803234355525965987071, 9803234355530954362111, 10953302443211727306751, 13479447061990845223993, 17383762203182467708417, 18505519322966204489971] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00694_457,
      near_prefix_0_numeric_00695_457,
      near_prefix_0_numeric_00696_457,
      near_prefix_0_numeric_00697_457,
      near_prefix_0_numeric_00698_457,
      near_prefix_0_numeric_00699_457,
      near_prefix_0_numeric_00700_457,
      near_prefix_0_numeric_00701_457,
      near_prefix_0_numeric_00702_457,
      near_prefix_0_numeric_00703_457,
      near_prefix_0_numeric_00704_457,
      near_prefix_0_numeric_00705_457, trivial⟩

#print axioms near_prefix_0_join_00044_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
