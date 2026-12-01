import Erdos1052Z11NearPrefixWeightCheck457SecondFartherJoin003
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherJoin004
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0065
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0066
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0068
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0069
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0070
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0071
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0072
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0073
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0074
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0075
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0076
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0077
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0078
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0079
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0080

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_3_join_00025_457 : nearPrefixAtSecondCheck457 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 = [314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00385_457,
      near_prefix_3_numeric_00386_457,
      near_prefix_3_join_00024_457,
      near_prefix_3_numeric_00402_457,
      near_prefix_3_numeric_00403_457,
      near_prefix_3_numeric_00404_457,
      near_prefix_3_numeric_00405_457,
      near_prefix_3_numeric_00406_457,
      near_prefix_3_numeric_00407_457,
      near_prefix_3_numeric_00408_457,
      near_prefix_3_numeric_00409_457,
      near_prefix_3_numeric_00410_457,
      near_prefix_3_numeric_00411_457, trivial⟩

theorem near_prefix_3_join_00026_457 : nearPrefixAtSecondCheck457 57541523968855453 40509232342592651263 81018465710462545231 314422407899058274303 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 40509232342592651263 81018465710462545231 314422407899058274303 = [342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00412_457,
      near_prefix_3_numeric_00413_457,
      near_prefix_3_numeric_00414_457,
      near_prefix_3_numeric_00415_457,
      near_prefix_3_numeric_00416_457,
      near_prefix_3_numeric_00417_457,
      near_prefix_3_numeric_00418_457,
      near_prefix_3_numeric_00419_457,
      near_prefix_3_numeric_00420_457,
      near_prefix_3_numeric_00421_457,
      near_prefix_3_numeric_00422_457, trivial⟩

theorem near_prefix_3_join_00027_457 : nearPrefixAtFirstCheck457 57541523968855453 40509232342592651263 81018465710462545231 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523968855453 40509232342592651263 81018465710462545231 = [104485412229994807747, 117845041088275939327, 177917354031751407391, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_join_00018_457,
      near_prefix_3_join_00022_457,
      near_prefix_3_join_00023_457,
      near_prefix_3_join_00025_457,
      near_prefix_3_join_00026_457,
      near_prefix_3_numeric_00423_457,
      near_prefix_3_numeric_00424_457,
      near_prefix_3_numeric_00425_457,
      near_prefix_3_numeric_00426_457,
      near_prefix_3_numeric_00427_457,
      near_prefix_3_numeric_00428_457,
      near_prefix_3_numeric_00429_457,
      near_prefix_3_numeric_00430_457,
      near_prefix_3_numeric_00431_457,
      near_prefix_3_numeric_00432_457, trivial⟩

theorem near_prefix_3_join_00028_457 : nearPrefixAtThirdCheck457 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 = [487300670404803166207, 527497616439822516223, 648147725985517666303, 891203123142730227457, 921302829984080986111, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00438_457,
      near_prefix_3_numeric_00439_457,
      near_prefix_3_numeric_00440_457,
      near_prefix_3_numeric_00441_457,
      near_prefix_3_numeric_00442_457,
      near_prefix_3_numeric_00443_457,
      near_prefix_3_numeric_00444_457,
      near_prefix_3_numeric_00445_457,
      near_prefix_3_numeric_00446_457,
      near_prefix_3_numeric_00447_457,
      near_prefix_3_numeric_00448_457,
      near_prefix_3_numeric_00449_457, trivial⟩

theorem near_prefix_3_join_00029_457 : nearPrefixAtSecondCheck457 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 = [177917354031751407391, 202913604079687311403, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 648147725985517666303, 891203123142730227457, 921302829984080986111, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00433_457,
      near_prefix_3_numeric_00434_457,
      near_prefix_3_numeric_00435_457,
      near_prefix_3_numeric_00436_457,
      near_prefix_3_numeric_00437_457,
      near_prefix_3_join_00028_457,
      near_prefix_3_numeric_00450_457,
      near_prefix_3_numeric_00451_457,
      near_prefix_3_numeric_00452_457,
      near_prefix_3_numeric_00453_457,
      near_prefix_3_numeric_00454_457,
      near_prefix_3_numeric_00455_457,
      near_prefix_3_numeric_00456_457,
      near_prefix_3_numeric_00457_457,
      near_prefix_3_numeric_00458_457,
      near_prefix_3_numeric_00459_457,
      near_prefix_3_numeric_00460_457, trivial⟩

#print axioms near_prefix_3_join_00029_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
