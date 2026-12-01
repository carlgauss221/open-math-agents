import Erdos1052Z11NearPrefixWeightCheck457SecondFartherJoin006
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0087
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0089
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0090
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0091
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0092
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0093
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0094
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0095
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0096
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0097
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0098

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_3_join_00035_457 : nearPrefixAtSecondCheck457 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 = [202913604079687311403, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00496_457,
      near_prefix_3_join_00034_457,
      near_prefix_3_numeric_00515_457,
      near_prefix_3_numeric_00516_457,
      near_prefix_3_numeric_00517_457,
      near_prefix_3_numeric_00518_457,
      near_prefix_3_numeric_00519_457,
      near_prefix_3_numeric_00520_457,
      near_prefix_3_numeric_00521_457,
      near_prefix_3_numeric_00522_457,
      near_prefix_3_numeric_00523_457,
      near_prefix_3_numeric_00524_457,
      near_prefix_3_numeric_00525_457, trivial⟩

theorem near_prefix_3_join_00036_457 : nearPrefixAtThirdCheck457 57541523968855453 40509232342592651263 117845041088275939327 202913604079687311403 222800780807521697791 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 40509232342592651263 117845041088275939327 202913604079687311403 222800780807521697791 = [314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00526_457,
      near_prefix_3_numeric_00527_457,
      near_prefix_3_numeric_00528_457,
      near_prefix_3_numeric_00529_457,
      near_prefix_3_numeric_00530_457,
      near_prefix_3_numeric_00531_457,
      near_prefix_3_numeric_00532_457,
      near_prefix_3_numeric_00533_457,
      near_prefix_3_numeric_00534_457,
      near_prefix_3_numeric_00535_457,
      near_prefix_3_numeric_00536_457,
      near_prefix_3_numeric_00537_457,
      near_prefix_3_numeric_00538_457,
      near_prefix_3_numeric_00539_457, trivial⟩

theorem near_prefix_3_join_00037_457 : nearPrefixAtSecondCheck457 57541523968855453 40509232342592651263 117845041088275939327 202913604079687311403 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 40509232342592651263 117845041088275939327 202913604079687311403 = [222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_join_00036_457,
      near_prefix_3_numeric_00540_457,
      near_prefix_3_numeric_00541_457,
      near_prefix_3_numeric_00542_457,
      near_prefix_3_numeric_00543_457,
      near_prefix_3_numeric_00544_457,
      near_prefix_3_numeric_00545_457,
      near_prefix_3_numeric_00546_457,
      near_prefix_3_numeric_00547_457,
      near_prefix_3_numeric_00548_457,
      near_prefix_3_numeric_00549_457, trivial⟩

theorem near_prefix_3_join_00038_457 : nearPrefixAtSecondCheck457 57541523968855453 40509232342592651263 117845041088275939327 222800780807521697791 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 40509232342592651263 117845041088275939327 222800780807521697791 = [314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00550_457,
      near_prefix_3_numeric_00551_457,
      near_prefix_3_numeric_00552_457,
      near_prefix_3_numeric_00553_457,
      near_prefix_3_numeric_00554_457,
      near_prefix_3_numeric_00555_457,
      near_prefix_3_numeric_00556_457,
      near_prefix_3_numeric_00557_457,
      near_prefix_3_numeric_00558_457,
      near_prefix_3_numeric_00559_457,
      near_prefix_3_numeric_00560_457, trivial⟩

theorem near_prefix_3_join_00039_457 : nearPrefixAtFirstCheck457 57541523968855453 40509232342592651263 117845041088275939327 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523968855453 40509232342592651263 117845041088275939327 = [177917354031751407391, 202913604079687311403, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_join_00035_457,
      near_prefix_3_join_00037_457,
      near_prefix_3_join_00038_457,
      near_prefix_3_numeric_00561_457,
      near_prefix_3_numeric_00562_457,
      near_prefix_3_numeric_00563_457,
      near_prefix_3_numeric_00564_457,
      near_prefix_3_numeric_00565_457,
      near_prefix_3_numeric_00566_457,
      near_prefix_3_numeric_00567_457, trivial⟩

#print axioms near_prefix_3_join_00039_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
