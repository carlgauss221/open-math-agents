import Erdos1052Z11NearPrefixWeightCheck457SecondNearJoin009
import Erdos1052Z11NearPrefixWeightCheck457SecondNearJoin010
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0146
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0147
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0148
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0149
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0150
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0151
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0152
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0153
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0154
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0155
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0156
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0157
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0158
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0159
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0160
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0161
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0162

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_join_00055_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 891203123142730227457 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 891203123142730227457 = [921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 6586324892829310687651] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00910_457,
      near_prefix_2_numeric_00911_457,
      near_prefix_2_numeric_00912_457,
      near_prefix_2_numeric_00913_457,
      near_prefix_2_numeric_00914_457,
      near_prefix_2_numeric_00915_457,
      near_prefix_2_numeric_00916_457,
      near_prefix_2_numeric_00917_457,
      near_prefix_2_numeric_00918_457,
      near_prefix_2_numeric_00919_457,
      near_prefix_2_numeric_00920_457,
      near_prefix_2_numeric_00921_457,
      near_prefix_2_numeric_00922_457, trivial⟩

theorem near_prefix_2_join_00056_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 921302829984080986111 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 921302829984080986111 = [935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00923_457,
      near_prefix_2_numeric_00924_457,
      near_prefix_2_numeric_00925_457,
      near_prefix_2_numeric_00926_457,
      near_prefix_2_numeric_00927_457,
      near_prefix_2_numeric_00928_457,
      near_prefix_2_numeric_00929_457,
      near_prefix_2_numeric_00930_457,
      near_prefix_2_numeric_00931_457,
      near_prefix_2_numeric_00932_457,
      near_prefix_2_numeric_00933_457,
      near_prefix_2_numeric_00934_457,
      near_prefix_2_numeric_00935_457, trivial⟩

theorem near_prefix_2_join_00057_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 935394667426513682431 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 935394667426513682431 = [942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00936_457,
      near_prefix_2_numeric_00937_457,
      near_prefix_2_numeric_00938_457,
      near_prefix_2_numeric_00939_457,
      near_prefix_2_numeric_00940_457,
      near_prefix_2_numeric_00941_457,
      near_prefix_2_numeric_00942_457,
      near_prefix_2_numeric_00943_457,
      near_prefix_2_numeric_00944_457,
      near_prefix_2_numeric_00945_457,
      near_prefix_2_numeric_00946_457,
      near_prefix_2_numeric_00947_457,
      near_prefix_2_numeric_00948_457, trivial⟩

theorem near_prefix_2_join_00058_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 = [1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00949_457,
      near_prefix_2_numeric_00950_457,
      near_prefix_2_numeric_00951_457,
      near_prefix_2_numeric_00952_457,
      near_prefix_2_numeric_00953_457,
      near_prefix_2_numeric_00954_457,
      near_prefix_2_numeric_00955_457,
      near_prefix_2_numeric_00956_457,
      near_prefix_2_numeric_00957_457,
      near_prefix_2_numeric_00958_457,
      near_prefix_2_numeric_00959_457,
      near_prefix_2_numeric_00960_457, trivial⟩

theorem near_prefix_2_join_00059_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 = [487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_join_00046_457,
      near_prefix_2_join_00048_457,
      near_prefix_2_join_00051_457,
      near_prefix_2_join_00054_457,
      near_prefix_2_join_00055_457,
      near_prefix_2_join_00056_457,
      near_prefix_2_join_00057_457,
      near_prefix_2_join_00058_457,
      near_prefix_2_numeric_00961_457,
      near_prefix_2_numeric_00962_457,
      near_prefix_2_numeric_00963_457,
      near_prefix_2_numeric_00964_457,
      near_prefix_2_numeric_00965_457,
      near_prefix_2_numeric_00966_457,
      near_prefix_2_numeric_00967_457,
      near_prefix_2_numeric_00968_457,
      near_prefix_2_numeric_00969_457,
      near_prefix_2_numeric_00970_457,
      near_prefix_2_numeric_00971_457,
      near_prefix_2_numeric_00972_457, trivial⟩

#print axioms near_prefix_2_join_00059_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
