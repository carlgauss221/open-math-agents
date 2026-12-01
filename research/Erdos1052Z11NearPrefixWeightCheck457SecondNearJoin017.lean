import Erdos1052Z11NearPrefixWeightCheck457SecondNearJoin016
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0233
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0234
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0235
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0236
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0237
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0238
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0239
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0240
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0241
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0242
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0243
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0244
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0245
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0246
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0247

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_join_00085_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 648147725985517666303 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 648147725985517666303 = [891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_01323_457,
      near_prefix_2_numeric_01324_457,
      near_prefix_2_numeric_01325_457,
      near_prefix_2_numeric_01326_457,
      near_prefix_2_numeric_01327_457,
      near_prefix_2_numeric_01328_457,
      near_prefix_2_numeric_01329_457,
      near_prefix_2_numeric_01330_457,
      near_prefix_2_numeric_01331_457,
      near_prefix_2_numeric_01332_457,
      near_prefix_2_numeric_01333_457,
      near_prefix_2_numeric_01334_457,
      near_prefix_2_numeric_01335_457, trivial⟩

theorem near_prefix_2_join_00086_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 = [421232720687428272127, 487300670404803166207, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_join_00083_457,
      near_prefix_2_join_00084_457,
      near_prefix_2_numeric_01322_457,
      near_prefix_2_join_00085_457,
      near_prefix_2_numeric_01336_457,
      near_prefix_2_numeric_01337_457,
      near_prefix_2_numeric_01338_457,
      near_prefix_2_numeric_01339_457,
      near_prefix_2_numeric_01340_457,
      near_prefix_2_numeric_01341_457,
      near_prefix_2_numeric_01342_457,
      near_prefix_2_numeric_01343_457,
      near_prefix_2_numeric_01344_457,
      near_prefix_2_numeric_01345_457,
      near_prefix_2_numeric_01346_457,
      near_prefix_2_numeric_01347_457, trivial⟩

theorem near_prefix_2_join_00087_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 342821937246779184127 421232720687428272127 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 342821937246779184127 421232720687428272127 = [487300670404803166207, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_01348_457,
      near_prefix_2_numeric_01349_457,
      near_prefix_2_numeric_01350_457,
      near_prefix_2_numeric_01351_457,
      near_prefix_2_numeric_01352_457,
      near_prefix_2_numeric_01353_457,
      near_prefix_2_numeric_01354_457,
      near_prefix_2_numeric_01355_457,
      near_prefix_2_numeric_01356_457,
      near_prefix_2_numeric_01357_457,
      near_prefix_2_numeric_01358_457,
      near_prefix_2_numeric_01359_457,
      near_prefix_2_numeric_01360_457, trivial⟩

theorem near_prefix_2_join_00088_457 : nearPrefixAtFirstCheck457 57541523968855453 25364273089539473407 342821937246779184127 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523968855453 25364273089539473407 342821937246779184127 = [383634630657928331263, 421232720687428272127, 487300670404803166207, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_join_00086_457,
      near_prefix_2_join_00087_457,
      near_prefix_2_numeric_01361_457,
      near_prefix_2_numeric_01362_457,
      near_prefix_2_numeric_01363_457,
      near_prefix_2_numeric_01364_457,
      near_prefix_2_numeric_01365_457,
      near_prefix_2_numeric_01366_457,
      near_prefix_2_numeric_01367_457,
      near_prefix_2_numeric_01368_457,
      near_prefix_2_numeric_01369_457,
      near_prefix_2_numeric_01370_457,
      near_prefix_2_numeric_01371_457,
      near_prefix_2_numeric_01372_457, trivial⟩

theorem near_prefix_2_join_00089_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 = [527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_01373_457,
      near_prefix_2_numeric_01374_457,
      near_prefix_2_numeric_01375_457,
      near_prefix_2_numeric_01376_457,
      near_prefix_2_numeric_01377_457,
      near_prefix_2_numeric_01378_457,
      near_prefix_2_numeric_01379_457,
      near_prefix_2_numeric_01380_457,
      near_prefix_2_numeric_01381_457,
      near_prefix_2_numeric_01382_457,
      near_prefix_2_numeric_01383_457,
      near_prefix_2_numeric_01384_457,
      near_prefix_2_numeric_01385_457,
      near_prefix_2_numeric_01386_457, trivial⟩

#print axioms near_prefix_2_join_00089_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
