import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin021
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0315
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0316
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0317
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0318
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0319
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0320
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0321
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0322
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0323
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0324

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_join_00110_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 648147725985517666303 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 648147725985517666303 = [842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01897_457,
      near_prefix_0_numeric_01898_457,
      near_prefix_0_numeric_01899_457,
      near_prefix_0_numeric_01900_457,
      near_prefix_0_numeric_01901_457,
      near_prefix_0_numeric_01902_457,
      near_prefix_0_numeric_01903_457,
      near_prefix_0_numeric_01904_457,
      near_prefix_0_numeric_01905_457,
      near_prefix_0_numeric_01906_457,
      near_prefix_0_numeric_01907_457,
      near_prefix_0_numeric_01908_457,
      near_prefix_0_numeric_01909_457,
      near_prefix_0_numeric_01910_457, trivial⟩

theorem near_prefix_0_join_00111_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 = [421232720687428272127, 487300670404803166207, 498650091216252698623, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00107_457,
      near_prefix_0_join_00108_457,
      near_prefix_0_join_00109_457,
      near_prefix_0_numeric_01896_457,
      near_prefix_0_join_00110_457,
      near_prefix_0_numeric_01911_457,
      near_prefix_0_numeric_01912_457,
      near_prefix_0_numeric_01913_457,
      near_prefix_0_numeric_01914_457,
      near_prefix_0_numeric_01915_457,
      near_prefix_0_numeric_01916_457,
      near_prefix_0_numeric_01917_457,
      near_prefix_0_numeric_01918_457,
      near_prefix_0_numeric_01919_457,
      near_prefix_0_numeric_01920_457,
      near_prefix_0_numeric_01921_457,
      near_prefix_0_numeric_01922_457,
      near_prefix_0_numeric_01923_457, trivial⟩

theorem near_prefix_0_join_00112_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 = [487300670404803166207, 498650091216252698623, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2450808588881491496767] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01924_457,
      near_prefix_0_numeric_01925_457,
      near_prefix_0_numeric_01926_457,
      near_prefix_0_numeric_01927_457,
      near_prefix_0_numeric_01928_457,
      near_prefix_0_numeric_01929_457,
      near_prefix_0_numeric_01930_457,
      near_prefix_0_numeric_01931_457,
      near_prefix_0_numeric_01932_457,
      near_prefix_0_numeric_01933_457,
      near_prefix_0_numeric_01934_457,
      near_prefix_0_numeric_01935_457,
      near_prefix_0_numeric_01936_457,
      near_prefix_0_numeric_01937_457,
      near_prefix_0_numeric_01938_457, trivial⟩

theorem near_prefix_0_join_00113_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 = [498650091216252698623, 574669824898593973831, 648147725985517666303, 842465452428012702013, 935394667426513682431, 942757631008264484863, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01939_457,
      near_prefix_0_numeric_01940_457,
      near_prefix_0_numeric_01941_457,
      near_prefix_0_numeric_01942_457,
      near_prefix_0_numeric_01943_457,
      near_prefix_0_numeric_01944_457,
      near_prefix_0_numeric_01945_457,
      near_prefix_0_numeric_01946_457,
      near_prefix_0_numeric_01947_457,
      near_prefix_0_numeric_01948_457,
      near_prefix_0_numeric_01949_457,
      near_prefix_0_numeric_01950_457,
      near_prefix_0_numeric_01951_457, trivial⟩

theorem near_prefix_0_join_00114_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 342821937246779184127 498650091216252698623 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 342821937246779184127 498650091216252698623 = [574669824898593973831, 648147725985517666303, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01952_457,
      near_prefix_0_numeric_01953_457,
      near_prefix_0_numeric_01954_457,
      near_prefix_0_numeric_01955_457,
      near_prefix_0_numeric_01956_457,
      near_prefix_0_numeric_01957_457,
      near_prefix_0_numeric_01958_457,
      near_prefix_0_numeric_01959_457,
      near_prefix_0_numeric_01960_457,
      near_prefix_0_numeric_01961_457,
      near_prefix_0_numeric_01962_457,
      near_prefix_0_numeric_01963_457, trivial⟩

#print axioms near_prefix_0_join_00114_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
