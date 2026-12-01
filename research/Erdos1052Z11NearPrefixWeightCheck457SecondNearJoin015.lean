import Erdos1052Z11NearPrefixWeightCheck457SecondNearJoin014
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0207
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0208
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0209
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0210
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0211
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0212
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0213
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0214
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0215
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0216
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0217
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0218
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0219
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0220
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0221
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0222

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_join_00075_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 487300670404803166207 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 487300670404803166207 = [648147725985517666303, 891203123142730227457, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_join_00074_457,
      near_prefix_2_numeric_01193_457,
      near_prefix_2_numeric_01194_457,
      near_prefix_2_numeric_01195_457,
      near_prefix_2_numeric_01196_457,
      near_prefix_2_numeric_01197_457,
      near_prefix_2_numeric_01198_457,
      near_prefix_2_numeric_01199_457,
      near_prefix_2_numeric_01200_457,
      near_prefix_2_numeric_01201_457,
      near_prefix_2_numeric_01202_457,
      near_prefix_2_numeric_01203_457,
      near_prefix_2_numeric_01204_457, trivial⟩

theorem near_prefix_2_join_00076_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 527497616439822516223 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 527497616439822516223 = [574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_01205_457,
      near_prefix_2_numeric_01206_457,
      near_prefix_2_numeric_01207_457,
      near_prefix_2_numeric_01208_457,
      near_prefix_2_numeric_01209_457,
      near_prefix_2_numeric_01210_457,
      near_prefix_2_numeric_01211_457,
      near_prefix_2_numeric_01212_457,
      near_prefix_2_numeric_01213_457,
      near_prefix_2_numeric_01214_457,
      near_prefix_2_numeric_01215_457,
      near_prefix_2_numeric_01216_457,
      near_prefix_2_numeric_01217_457,
      near_prefix_2_numeric_01218_457,
      near_prefix_2_numeric_01219_457, trivial⟩

theorem near_prefix_2_join_00077_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 648147725985517666303 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 648147725985517666303 = [891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_01221_457,
      near_prefix_2_numeric_01222_457,
      near_prefix_2_numeric_01223_457,
      near_prefix_2_numeric_01224_457,
      near_prefix_2_numeric_01225_457,
      near_prefix_2_numeric_01226_457,
      near_prefix_2_numeric_01227_457,
      near_prefix_2_numeric_01228_457,
      near_prefix_2_numeric_01229_457,
      near_prefix_2_numeric_01230_457,
      near_prefix_2_numeric_01231_457,
      near_prefix_2_numeric_01232_457,
      near_prefix_2_numeric_01233_457,
      near_prefix_2_numeric_01234_457, trivial⟩

theorem near_prefix_2_join_00078_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 = [421232720687428272127, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_join_00073_457,
      near_prefix_2_join_00075_457,
      near_prefix_2_join_00076_457,
      near_prefix_2_numeric_01220_457,
      near_prefix_2_join_00077_457,
      near_prefix_2_numeric_01235_457,
      near_prefix_2_numeric_01236_457,
      near_prefix_2_numeric_01237_457,
      near_prefix_2_numeric_01238_457,
      near_prefix_2_numeric_01239_457,
      near_prefix_2_numeric_01240_457,
      near_prefix_2_numeric_01241_457,
      near_prefix_2_numeric_01242_457,
      near_prefix_2_numeric_01243_457,
      near_prefix_2_numeric_01244_457,
      near_prefix_2_numeric_01245_457,
      near_prefix_2_numeric_01246_457, trivial⟩

theorem near_prefix_2_join_00079_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 = [487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2721148123422585257983] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_01247_457,
      near_prefix_2_numeric_01248_457,
      near_prefix_2_numeric_01249_457,
      near_prefix_2_numeric_01250_457,
      near_prefix_2_numeric_01251_457,
      near_prefix_2_numeric_01252_457,
      near_prefix_2_numeric_01253_457,
      near_prefix_2_numeric_01254_457,
      near_prefix_2_numeric_01255_457,
      near_prefix_2_numeric_01256_457,
      near_prefix_2_numeric_01257_457,
      near_prefix_2_numeric_01258_457,
      near_prefix_2_numeric_01259_457,
      near_prefix_2_numeric_01260_457, trivial⟩

#print axioms near_prefix_2_join_00079_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
