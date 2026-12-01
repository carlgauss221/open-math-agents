import Erdos1052Z11NearPrefixWeightCheck457FirstFartherJoin004
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherJoin005
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0091
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0092
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0093
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0094
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0095
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0096
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0097
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0098
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0099
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0100
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0101
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0102
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0103
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0104
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0105

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_join_00030_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 81018465710462545231 383634630657928331263 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 81018465710462545231 383634630657928331263 = [487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00504_457,
      near_prefix_1_numeric_00505_457,
      near_prefix_1_numeric_00506_457,
      near_prefix_1_numeric_00507_457,
      near_prefix_1_numeric_00508_457,
      near_prefix_1_numeric_00509_457,
      near_prefix_1_numeric_00510_457,
      near_prefix_1_numeric_00511_457,
      near_prefix_1_numeric_00512_457, trivial⟩

theorem near_prefix_1_join_00031_457 : nearPrefixAtFirstCheck457 57541523965341613 40509232342592651263 81018465710462545231 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523965341613 40509232342592651263 81018465710462545231 = [104485412229994807747, 111400390403704158943, 117845041088275939327, 177917354031751407391, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_join_00020_457,
      near_prefix_1_join_00021_457,
      near_prefix_1_join_00025_457,
      near_prefix_1_join_00026_457,
      near_prefix_1_join_00028_457,
      near_prefix_1_join_00029_457,
      near_prefix_1_numeric_00503_457,
      near_prefix_1_join_00030_457,
      near_prefix_1_numeric_00513_457,
      near_prefix_1_numeric_00514_457,
      near_prefix_1_numeric_00515_457,
      near_prefix_1_numeric_00516_457,
      near_prefix_1_numeric_00517_457,
      near_prefix_1_numeric_00518_457,
      near_prefix_1_numeric_00519_457,
      near_prefix_1_numeric_00520_457,
      near_prefix_1_numeric_00521_457, trivial⟩

theorem near_prefix_1_join_00032_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 = [177917354031751407391, 202913604079687311403, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 648147725985517666303, 921302829984080986111, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00522_457,
      near_prefix_1_numeric_00523_457,
      near_prefix_1_numeric_00524_457,
      near_prefix_1_numeric_00525_457,
      near_prefix_1_numeric_00526_457,
      near_prefix_1_numeric_00527_457,
      near_prefix_1_numeric_00528_457,
      near_prefix_1_numeric_00529_457,
      near_prefix_1_numeric_00530_457,
      near_prefix_1_numeric_00531_457,
      near_prefix_1_numeric_00532_457,
      near_prefix_1_numeric_00533_457,
      near_prefix_1_numeric_00534_457,
      near_prefix_1_numeric_00535_457,
      near_prefix_1_numeric_00536_457,
      near_prefix_1_numeric_00537_457, trivial⟩

theorem near_prefix_1_join_00033_457 : nearPrefixAtThirdCheck457 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 = [487300670404803166207, 498650091216252698623, 527497616439822516223, 648147725985517666303, 842465452428012702013, 921302829984080986111, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2450808588881491496767] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00543_457,
      near_prefix_1_numeric_00544_457,
      near_prefix_1_numeric_00545_457,
      near_prefix_1_numeric_00546_457,
      near_prefix_1_numeric_00547_457,
      near_prefix_1_numeric_00548_457,
      near_prefix_1_numeric_00549_457,
      near_prefix_1_numeric_00550_457,
      near_prefix_1_numeric_00551_457,
      near_prefix_1_numeric_00552_457,
      near_prefix_1_numeric_00553_457,
      near_prefix_1_numeric_00554_457,
      near_prefix_1_numeric_00555_457,
      near_prefix_1_numeric_00556_457, trivial⟩

theorem near_prefix_1_join_00034_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 = [177917354031751407391, 202913604079687311403, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 498650091216252698623, 527497616439822516223, 648147725985517666303, 842465452428012702013, 921302829984080986111, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00538_457,
      near_prefix_1_numeric_00539_457,
      near_prefix_1_numeric_00540_457,
      near_prefix_1_numeric_00541_457,
      near_prefix_1_numeric_00542_457,
      near_prefix_1_join_00033_457,
      near_prefix_1_numeric_00557_457,
      near_prefix_1_numeric_00558_457,
      near_prefix_1_numeric_00559_457,
      near_prefix_1_numeric_00560_457,
      near_prefix_1_numeric_00561_457,
      near_prefix_1_numeric_00562_457,
      near_prefix_1_numeric_00563_457,
      near_prefix_1_numeric_00564_457,
      near_prefix_1_numeric_00565_457,
      near_prefix_1_numeric_00566_457,
      near_prefix_1_numeric_00567_457,
      near_prefix_1_numeric_00568_457, trivial⟩

#print axioms near_prefix_1_join_00034_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
