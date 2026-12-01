import Erdos1052Z11NearPrefixWeightCheck457SecondNearJoin019
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0270
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0271
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0272
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0273
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0274
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0275
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0276
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0277
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0278
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0279
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0280
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0281
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0282

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_join_00100_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 421232720687428272127 527497616439822516223 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 421232720687428272127 527497616439822516223 = [574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_01508_457,
      near_prefix_2_numeric_01509_457,
      near_prefix_2_numeric_01510_457,
      near_prefix_2_numeric_01511_457,
      near_prefix_2_numeric_01512_457,
      near_prefix_2_numeric_01513_457,
      near_prefix_2_numeric_01514_457,
      near_prefix_2_numeric_01515_457,
      near_prefix_2_numeric_01516_457,
      near_prefix_2_numeric_01517_457,
      near_prefix_2_numeric_01518_457,
      near_prefix_2_numeric_01519_457, trivial⟩

theorem near_prefix_2_join_00101_457 : nearPrefixAtFirstCheck457 57541523968855453 25364273089539473407 421232720687428272127 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523968855453 25364273089539473407 421232720687428272127 = [487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_join_00099_457,
      near_prefix_2_join_00100_457,
      near_prefix_2_numeric_01520_457,
      near_prefix_2_numeric_01521_457,
      near_prefix_2_numeric_01522_457,
      near_prefix_2_numeric_01523_457,
      near_prefix_2_numeric_01524_457,
      near_prefix_2_numeric_01525_457,
      near_prefix_2_numeric_01526_457,
      near_prefix_2_numeric_01527_457,
      near_prefix_2_numeric_01528_457,
      near_prefix_2_numeric_01529_457,
      near_prefix_2_numeric_01530_457, trivial⟩

theorem near_prefix_2_join_00102_457 : nearPrefixAtFirstCheck457 57541523968855453 25364273089539473407 487300670404803166207 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523968855453 25364273089539473407 487300670404803166207 = [527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_01531_457,
      near_prefix_2_numeric_01532_457,
      near_prefix_2_numeric_01533_457,
      near_prefix_2_numeric_01534_457,
      near_prefix_2_numeric_01535_457,
      near_prefix_2_numeric_01536_457,
      near_prefix_2_numeric_01537_457,
      near_prefix_2_numeric_01538_457,
      near_prefix_2_numeric_01539_457, trivial⟩

theorem near_prefix_2_join_00103_457 : nearPrefixAtFirstCheck457 57541523968855453 25364273089539473407 527497616439822516223 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523968855453 25364273089539473407 527497616439822516223 = [574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_01540_457,
      near_prefix_2_numeric_01541_457,
      near_prefix_2_numeric_01542_457,
      near_prefix_2_numeric_01543_457,
      near_prefix_2_numeric_01544_457,
      near_prefix_2_numeric_01545_457,
      near_prefix_2_numeric_01546_457,
      near_prefix_2_numeric_01547_457,
      near_prefix_2_numeric_01548_457, trivial⟩

theorem near_prefix_2_join_00104_457 : nearPrefixAtFirstCheck457 57541523968855453 25364273089539473407 574669824898593973831 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523968855453 25364273089539473407 574669824898593973831 = [648147725985517666303, 921302829984080986111, 942757631008264484863, 1149339649797187947661, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_01549_457,
      near_prefix_2_numeric_01550_457,
      near_prefix_2_numeric_01551_457,
      near_prefix_2_numeric_01552_457,
      near_prefix_2_numeric_01553_457,
      near_prefix_2_numeric_01554_457,
      near_prefix_2_numeric_01555_457,
      near_prefix_2_numeric_01556_457, trivial⟩

#print axioms near_prefix_2_join_00104_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
