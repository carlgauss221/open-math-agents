import Erdos1052Z11NearPrefixWeightCheck457FirstFartherJoin004
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0063
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0064
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0074
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0075
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0076
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0077
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0079
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0080
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0081
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0082
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0083
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0084
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0085
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0086
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0087
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0088
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0089
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0090

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_join_00025_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 = [314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00328_457,
      near_prefix_1_numeric_00329_457,
      near_prefix_1_join_00023_457,
      near_prefix_1_numeric_00409_457,
      near_prefix_1_numeric_00410_457,
      near_prefix_1_numeric_00411_457,
      near_prefix_1_numeric_00412_457,
      near_prefix_1_join_00024_457,
      near_prefix_1_numeric_00429_457,
      near_prefix_1_numeric_00430_457,
      near_prefix_1_numeric_00431_457,
      near_prefix_1_numeric_00432_457,
      near_prefix_1_numeric_00433_457,
      near_prefix_1_numeric_00434_457,
      near_prefix_1_numeric_00435_457,
      near_prefix_1_numeric_00436_457,
      near_prefix_1_numeric_00437_457,
      near_prefix_1_numeric_00438_457,
      near_prefix_1_numeric_00439_457,
      near_prefix_1_numeric_00440_457,
      near_prefix_1_numeric_00441_457,
      near_prefix_1_numeric_00442_457, trivial⟩

theorem near_prefix_1_join_00026_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 = [222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00443_457,
      near_prefix_1_numeric_00444_457,
      near_prefix_1_numeric_00445_457,
      near_prefix_1_numeric_00446_457,
      near_prefix_1_numeric_00447_457,
      near_prefix_1_numeric_00448_457,
      near_prefix_1_numeric_00449_457,
      near_prefix_1_numeric_00450_457,
      near_prefix_1_numeric_00451_457,
      near_prefix_1_numeric_00452_457,
      near_prefix_1_numeric_00453_457,
      near_prefix_1_numeric_00454_457,
      near_prefix_1_numeric_00455_457,
      near_prefix_1_numeric_00456_457,
      near_prefix_1_numeric_00457_457,
      near_prefix_1_numeric_00458_457,
      near_prefix_1_numeric_00459_457,
      near_prefix_1_numeric_00460_457,
      near_prefix_1_numeric_00461_457, trivial⟩

theorem near_prefix_1_join_00027_457 : nearPrefixAtThirdCheck457 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 383634630657928331263 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 383634630657928331263 = [487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00464_457,
      near_prefix_1_numeric_00465_457,
      near_prefix_1_numeric_00466_457,
      near_prefix_1_numeric_00467_457,
      near_prefix_1_numeric_00468_457,
      near_prefix_1_numeric_00469_457,
      near_prefix_1_numeric_00470_457,
      near_prefix_1_numeric_00471_457,
      near_prefix_1_numeric_00472_457,
      near_prefix_1_numeric_00473_457,
      near_prefix_1_numeric_00474_457,
      near_prefix_1_numeric_00475_457,
      near_prefix_1_numeric_00476_457,
      near_prefix_1_numeric_00477_457,
      near_prefix_1_numeric_00478_457,
      near_prefix_1_numeric_00479_457, trivial⟩

theorem near_prefix_1_join_00028_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 = [314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00462_457,
      near_prefix_1_numeric_00463_457,
      near_prefix_1_join_00027_457,
      near_prefix_1_numeric_00480_457,
      near_prefix_1_numeric_00481_457,
      near_prefix_1_numeric_00482_457,
      near_prefix_1_numeric_00483_457,
      near_prefix_1_numeric_00484_457,
      near_prefix_1_numeric_00485_457,
      near_prefix_1_numeric_00486_457,
      near_prefix_1_numeric_00487_457,
      near_prefix_1_numeric_00488_457,
      near_prefix_1_numeric_00489_457,
      near_prefix_1_numeric_00490_457, trivial⟩

theorem near_prefix_1_join_00029_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 81018465710462545231 314422407899058274303 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 81018465710462545231 314422407899058274303 = [342821937246779184127, 383634630657928331263, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00491_457,
      near_prefix_1_numeric_00492_457,
      near_prefix_1_numeric_00493_457,
      near_prefix_1_numeric_00494_457,
      near_prefix_1_numeric_00495_457,
      near_prefix_1_numeric_00496_457,
      near_prefix_1_numeric_00497_457,
      near_prefix_1_numeric_00498_457,
      near_prefix_1_numeric_00499_457,
      near_prefix_1_numeric_00500_457,
      near_prefix_1_numeric_00501_457,
      near_prefix_1_numeric_00502_457, trivial⟩

#print axioms near_prefix_1_join_00029_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
