import Erdos1052Z11NearPrefixWeightCheck457SecondNearJoin018
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0258
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0259
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0260
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0261
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0262
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0263
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0264
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0265
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0266
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0267
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0268
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0269

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_join_00095_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 383634630657928331263 527497616439822516223 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 383634630657928331263 527497616439822516223 = [574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_01451_457,
      near_prefix_2_numeric_01452_457,
      near_prefix_2_numeric_01453_457,
      near_prefix_2_numeric_01454_457,
      near_prefix_2_numeric_01455_457,
      near_prefix_2_numeric_01456_457,
      near_prefix_2_numeric_01457_457,
      near_prefix_2_numeric_01458_457,
      near_prefix_2_numeric_01459_457,
      near_prefix_2_numeric_01460_457,
      near_prefix_2_numeric_01461_457,
      near_prefix_2_numeric_01462_457,
      near_prefix_2_numeric_01463_457, trivial⟩

theorem near_prefix_2_join_00096_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 383634630657928331263 574669824898593973831 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 383634630657928331263 574669824898593973831 = [648147725985517666303, 921302829984080986111, 942757631008264484863, 1149339649797187947661, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_01464_457,
      near_prefix_2_numeric_01465_457,
      near_prefix_2_numeric_01466_457,
      near_prefix_2_numeric_01467_457,
      near_prefix_2_numeric_01468_457,
      near_prefix_2_numeric_01469_457,
      near_prefix_2_numeric_01470_457,
      near_prefix_2_numeric_01471_457,
      near_prefix_2_numeric_01472_457,
      near_prefix_2_numeric_01473_457,
      near_prefix_2_numeric_01474_457, trivial⟩

theorem near_prefix_2_join_00097_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 383634630657928331263 648147725985517666303 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 383634630657928331263 648147725985517666303 = [891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_01475_457,
      near_prefix_2_numeric_01476_457,
      near_prefix_2_numeric_01477_457,
      near_prefix_2_numeric_01478_457,
      near_prefix_2_numeric_01479_457,
      near_prefix_2_numeric_01480_457,
      near_prefix_2_numeric_01481_457,
      near_prefix_2_numeric_01482_457,
      near_prefix_2_numeric_01483_457,
      near_prefix_2_numeric_01484_457,
      near_prefix_2_numeric_01485_457, trivial⟩

theorem near_prefix_2_join_00098_457 : nearPrefixAtFirstCheck457 57541523968855453 25364273089539473407 383634630657928331263 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523968855453 25364273089539473407 383634630657928331263 = [421232720687428272127, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_join_00092_457,
      near_prefix_2_join_00094_457,
      near_prefix_2_join_00095_457,
      near_prefix_2_join_00096_457,
      near_prefix_2_join_00097_457,
      near_prefix_2_numeric_01486_457,
      near_prefix_2_numeric_01487_457,
      near_prefix_2_numeric_01488_457,
      near_prefix_2_numeric_01489_457,
      near_prefix_2_numeric_01490_457,
      near_prefix_2_numeric_01491_457,
      near_prefix_2_numeric_01492_457,
      near_prefix_2_numeric_01493_457,
      near_prefix_2_numeric_01494_457,
      near_prefix_2_numeric_01495_457, trivial⟩

theorem near_prefix_2_join_00099_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 421232720687428272127 487300670404803166207 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 421232720687428272127 487300670404803166207 = [527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_01496_457,
      near_prefix_2_numeric_01497_457,
      near_prefix_2_numeric_01498_457,
      near_prefix_2_numeric_01499_457,
      near_prefix_2_numeric_01500_457,
      near_prefix_2_numeric_01501_457,
      near_prefix_2_numeric_01502_457,
      near_prefix_2_numeric_01503_457,
      near_prefix_2_numeric_01504_457,
      near_prefix_2_numeric_01505_457,
      near_prefix_2_numeric_01506_457,
      near_prefix_2_numeric_01507_457, trivial⟩

#print axioms near_prefix_2_join_00099_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
