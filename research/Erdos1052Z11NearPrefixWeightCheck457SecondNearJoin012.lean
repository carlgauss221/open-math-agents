import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0163
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0164
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0165
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0166
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0167
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0168
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0169
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0170
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0171
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0172
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0173
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0175
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0176
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0177
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0178

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_join_00060_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 = [1994594657339799240703, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 8439961874473915773151, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 10970302006087645134847, 17383762203182467708417, 18505519322966204489971] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00973_457,
      near_prefix_2_numeric_00974_457,
      near_prefix_2_numeric_00975_457,
      near_prefix_2_numeric_00976_457,
      near_prefix_2_numeric_00977_457,
      near_prefix_2_numeric_00978_457,
      near_prefix_2_numeric_00979_457,
      near_prefix_2_numeric_00980_457,
      near_prefix_2_numeric_00981_457,
      near_prefix_2_numeric_00982_457,
      near_prefix_2_numeric_00983_457,
      near_prefix_2_numeric_00984_457, trivial⟩

theorem near_prefix_2_join_00061_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 = [1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151, 9803234355530954362111, 10953302443211727306751, 10970302006087645134847] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00985_457,
      near_prefix_2_numeric_00986_457,
      near_prefix_2_numeric_00987_457,
      near_prefix_2_numeric_00988_457,
      near_prefix_2_numeric_00989_457,
      near_prefix_2_numeric_00990_457,
      near_prefix_2_numeric_00991_457,
      near_prefix_2_numeric_00992_457,
      near_prefix_2_numeric_00993_457,
      near_prefix_2_numeric_00994_457,
      near_prefix_2_numeric_00995_457,
      near_prefix_2_numeric_00996_457,
      near_prefix_2_numeric_00997_457,
      near_prefix_2_numeric_00998_457, trivial⟩

theorem near_prefix_2_join_00062_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 648147725985517666303 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 648147725985517666303 = [1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_01000_457,
      near_prefix_2_numeric_01001_457,
      near_prefix_2_numeric_01002_457,
      near_prefix_2_numeric_01003_457,
      near_prefix_2_numeric_01004_457,
      near_prefix_2_numeric_01005_457,
      near_prefix_2_numeric_01006_457,
      near_prefix_2_numeric_01007_457,
      near_prefix_2_numeric_01008_457,
      near_prefix_2_numeric_01009_457,
      near_prefix_2_numeric_01010_457,
      near_prefix_2_numeric_01011_457,
      near_prefix_2_numeric_01012_457, trivial⟩

theorem near_prefix_2_join_00063_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 = [487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_join_00060_457,
      near_prefix_2_join_00061_457,
      near_prefix_2_numeric_00999_457,
      near_prefix_2_join_00062_457,
      near_prefix_2_numeric_01013_457,
      near_prefix_2_numeric_01014_457,
      near_prefix_2_numeric_01015_457,
      near_prefix_2_numeric_01016_457,
      near_prefix_2_numeric_01017_457,
      near_prefix_2_numeric_01018_457,
      near_prefix_2_numeric_01019_457,
      near_prefix_2_numeric_01020_457,
      near_prefix_2_numeric_01021_457,
      near_prefix_2_numeric_01022_457,
      near_prefix_2_numeric_01023_457,
      near_prefix_2_numeric_01024_457,
      near_prefix_2_numeric_01025_457, trivial⟩

theorem near_prefix_2_join_00064_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 648147725985517666303 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 648147725985517666303 = [891203123142730227457, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_01028_457,
      near_prefix_2_numeric_01029_457,
      near_prefix_2_numeric_01030_457,
      near_prefix_2_numeric_01031_457,
      near_prefix_2_numeric_01032_457,
      near_prefix_2_numeric_01033_457,
      near_prefix_2_numeric_01034_457,
      near_prefix_2_numeric_01035_457,
      near_prefix_2_numeric_01036_457,
      near_prefix_2_numeric_01037_457,
      near_prefix_2_numeric_01038_457,
      near_prefix_2_numeric_01039_457,
      near_prefix_2_numeric_01040_457,
      near_prefix_2_numeric_01041_457, trivial⟩

#print axioms near_prefix_2_join_00064_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
