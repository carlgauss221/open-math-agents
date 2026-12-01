import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin016
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0241
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0242
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0245
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0246
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0247
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0248
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0249
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0250
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0251
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0252
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0253
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0254
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0255
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0256
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0257
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0258

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_join_00085_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 = [527497616439822516223, 574669824898593973831, 648147725985517666303, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01496_457,
      near_prefix_0_numeric_01497_457,
      near_prefix_0_join_00084_457,
      near_prefix_0_numeric_01514_457,
      near_prefix_0_numeric_01515_457,
      near_prefix_0_numeric_01516_457,
      near_prefix_0_numeric_01517_457,
      near_prefix_0_numeric_01518_457,
      near_prefix_0_numeric_01519_457,
      near_prefix_0_numeric_01520_457,
      near_prefix_0_numeric_01521_457,
      near_prefix_0_numeric_01522_457,
      near_prefix_0_numeric_01523_457,
      near_prefix_0_numeric_01524_457,
      near_prefix_0_numeric_01525_457,
      near_prefix_0_numeric_01526_457, trivial⟩

theorem near_prefix_0_join_00086_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 648147725985517666303 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 648147725985517666303 = [842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01528_457,
      near_prefix_0_numeric_01529_457,
      near_prefix_0_numeric_01530_457,
      near_prefix_0_numeric_01531_457,
      near_prefix_0_numeric_01532_457,
      near_prefix_0_numeric_01533_457,
      near_prefix_0_numeric_01534_457,
      near_prefix_0_numeric_01535_457,
      near_prefix_0_numeric_01536_457,
      near_prefix_0_numeric_01537_457,
      near_prefix_0_numeric_01538_457,
      near_prefix_0_numeric_01539_457,
      near_prefix_0_numeric_01540_457,
      near_prefix_0_numeric_01541_457,
      near_prefix_0_numeric_01542_457,
      near_prefix_0_numeric_01543_457,
      near_prefix_0_numeric_01544_457, trivial⟩

theorem near_prefix_0_join_00087_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 = [574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01527_457,
      near_prefix_0_join_00086_457,
      near_prefix_0_numeric_01545_457,
      near_prefix_0_numeric_01546_457,
      near_prefix_0_numeric_01547_457,
      near_prefix_0_numeric_01548_457,
      near_prefix_0_numeric_01549_457,
      near_prefix_0_numeric_01550_457,
      near_prefix_0_numeric_01551_457,
      near_prefix_0_numeric_01552_457,
      near_prefix_0_numeric_01553_457,
      near_prefix_0_numeric_01554_457,
      near_prefix_0_numeric_01555_457,
      near_prefix_0_numeric_01556_457,
      near_prefix_0_numeric_01557_457,
      near_prefix_0_numeric_01558_457, trivial⟩

theorem near_prefix_0_join_00088_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 = [648147725985517666303, 842465452428012702013, 921302829984080986111, 942757631008264484863, 1149339649797187947661, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01559_457,
      near_prefix_0_numeric_01560_457,
      near_prefix_0_numeric_01561_457,
      near_prefix_0_numeric_01562_457,
      near_prefix_0_numeric_01563_457,
      near_prefix_0_numeric_01564_457,
      near_prefix_0_numeric_01565_457,
      near_prefix_0_numeric_01566_457,
      near_prefix_0_numeric_01567_457,
      near_prefix_0_numeric_01568_457,
      near_prefix_0_numeric_01569_457,
      near_prefix_0_numeric_01570_457,
      near_prefix_0_numeric_01571_457,
      near_prefix_0_numeric_01572_457, trivial⟩

theorem near_prefix_0_join_00089_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 = [842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01573_457,
      near_prefix_0_numeric_01574_457,
      near_prefix_0_numeric_01575_457,
      near_prefix_0_numeric_01576_457,
      near_prefix_0_numeric_01577_457,
      near_prefix_0_numeric_01578_457,
      near_prefix_0_numeric_01579_457,
      near_prefix_0_numeric_01580_457,
      near_prefix_0_numeric_01581_457,
      near_prefix_0_numeric_01582_457,
      near_prefix_0_numeric_01583_457,
      near_prefix_0_numeric_01584_457,
      near_prefix_0_numeric_01585_457,
      near_prefix_0_numeric_01586_457,
      near_prefix_0_numeric_01587_457, trivial⟩

#print axioms near_prefix_0_join_00089_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
