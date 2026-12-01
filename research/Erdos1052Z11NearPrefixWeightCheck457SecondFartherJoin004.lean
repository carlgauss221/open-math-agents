import Erdos1052Z11NearPrefixWeightCheck457SecondFartherJoin003
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0046
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0047
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0052
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0053
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0054
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0055
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0056
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0057
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0058
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0059
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0060
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0061
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0062
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0063
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0064
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0065
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0066
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0067
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0068

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_3_join_00020_457 : nearPrefixAtThirdCheck457 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 = [1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 10970302006087645134847] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_join_00019_457,
      near_prefix_3_numeric_00321_457,
      near_prefix_3_numeric_00322_457,
      near_prefix_3_numeric_00323_457,
      near_prefix_3_numeric_00324_457,
      near_prefix_3_numeric_00325_457,
      near_prefix_3_numeric_00326_457,
      near_prefix_3_numeric_00327_457,
      near_prefix_3_numeric_00328_457,
      near_prefix_3_numeric_00329_457,
      near_prefix_3_numeric_00330_457,
      near_prefix_3_numeric_00331_457,
      near_prefix_3_numeric_00332_457,
      near_prefix_3_numeric_00333_457,
      near_prefix_3_numeric_00334_457,
      near_prefix_3_numeric_00335_457, trivial⟩

theorem near_prefix_3_join_00021_457 : nearPrefixAtThirdCheck457 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 648147725985517666303 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 648147725985517666303 = [891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00339_457,
      near_prefix_3_numeric_00340_457,
      near_prefix_3_numeric_00341_457,
      near_prefix_3_numeric_00342_457,
      near_prefix_3_numeric_00343_457,
      near_prefix_3_numeric_00344_457,
      near_prefix_3_numeric_00345_457,
      near_prefix_3_numeric_00346_457,
      near_prefix_3_numeric_00347_457,
      near_prefix_3_numeric_00348_457,
      near_prefix_3_numeric_00349_457,
      near_prefix_3_numeric_00350_457,
      near_prefix_3_numeric_00351_457,
      near_prefix_3_numeric_00352_457,
      near_prefix_3_numeric_00353_457, trivial⟩

theorem near_prefix_3_join_00022_457 : nearPrefixAtSecondCheck457 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 = [314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00256_457,
      near_prefix_3_numeric_00257_457,
      near_prefix_3_join_00020_457,
      near_prefix_3_numeric_00336_457,
      near_prefix_3_numeric_00337_457,
      near_prefix_3_numeric_00338_457,
      near_prefix_3_join_00021_457,
      near_prefix_3_numeric_00354_457,
      near_prefix_3_numeric_00355_457,
      near_prefix_3_numeric_00356_457,
      near_prefix_3_numeric_00357_457,
      near_prefix_3_numeric_00358_457,
      near_prefix_3_numeric_00359_457,
      near_prefix_3_numeric_00360_457,
      near_prefix_3_numeric_00361_457,
      near_prefix_3_numeric_00362_457,
      near_prefix_3_numeric_00363_457,
      near_prefix_3_numeric_00364_457,
      near_prefix_3_numeric_00365_457,
      near_prefix_3_numeric_00366_457, trivial⟩

theorem near_prefix_3_join_00023_457 : nearPrefixAtSecondCheck457 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 = [222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00367_457,
      near_prefix_3_numeric_00368_457,
      near_prefix_3_numeric_00369_457,
      near_prefix_3_numeric_00370_457,
      near_prefix_3_numeric_00371_457,
      near_prefix_3_numeric_00372_457,
      near_prefix_3_numeric_00373_457,
      near_prefix_3_numeric_00374_457,
      near_prefix_3_numeric_00375_457,
      near_prefix_3_numeric_00376_457,
      near_prefix_3_numeric_00377_457,
      near_prefix_3_numeric_00378_457,
      near_prefix_3_numeric_00379_457,
      near_prefix_3_numeric_00380_457,
      near_prefix_3_numeric_00381_457,
      near_prefix_3_numeric_00382_457,
      near_prefix_3_numeric_00383_457,
      near_prefix_3_numeric_00384_457, trivial⟩

theorem near_prefix_3_join_00024_457 : nearPrefixAtThirdCheck457 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 383634630657928331263 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 383634630657928331263 = [487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00387_457,
      near_prefix_3_numeric_00388_457,
      near_prefix_3_numeric_00389_457,
      near_prefix_3_numeric_00390_457,
      near_prefix_3_numeric_00391_457,
      near_prefix_3_numeric_00392_457,
      near_prefix_3_numeric_00393_457,
      near_prefix_3_numeric_00394_457,
      near_prefix_3_numeric_00395_457,
      near_prefix_3_numeric_00396_457,
      near_prefix_3_numeric_00397_457,
      near_prefix_3_numeric_00398_457,
      near_prefix_3_numeric_00399_457,
      near_prefix_3_numeric_00400_457,
      near_prefix_3_numeric_00401_457, trivial⟩

#print axioms near_prefix_3_join_00024_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
