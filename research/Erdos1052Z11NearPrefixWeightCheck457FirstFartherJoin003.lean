import Erdos1052Z11NearPrefixWeightCheck457FirstFartherJoin002
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0044
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0045
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0046
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0047
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0048
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0049
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0050
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0051
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0052
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0053
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0054
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0055
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0056
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0057

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_join_00015_457 : nearPrefixAtThirdCheck457 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 = [487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1360574061077725959937, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00228_457,
      near_prefix_1_numeric_00229_457,
      near_prefix_1_numeric_00230_457,
      near_prefix_1_numeric_00231_457,
      near_prefix_1_numeric_00232_457,
      near_prefix_1_numeric_00233_457,
      near_prefix_1_numeric_00234_457,
      near_prefix_1_numeric_00235_457,
      near_prefix_1_numeric_00236_457,
      near_prefix_1_numeric_00237_457,
      near_prefix_1_numeric_00238_457,
      near_prefix_1_numeric_00239_457,
      near_prefix_1_numeric_00240_457,
      near_prefix_1_numeric_00241_457,
      near_prefix_1_numeric_00242_457,
      near_prefix_1_numeric_00243_457,
      near_prefix_1_numeric_00244_457,
      near_prefix_1_numeric_00245_457, trivial⟩

theorem near_prefix_1_join_00016_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 = [342821937246779184127, 383634630657928331263, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1360574061077725959937, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00227_457,
      near_prefix_1_join_00015_457,
      near_prefix_1_numeric_00246_457,
      near_prefix_1_numeric_00247_457,
      near_prefix_1_numeric_00248_457,
      near_prefix_1_numeric_00249_457,
      near_prefix_1_numeric_00250_457,
      near_prefix_1_numeric_00251_457,
      near_prefix_1_numeric_00252_457,
      near_prefix_1_numeric_00253_457,
      near_prefix_1_numeric_00254_457,
      near_prefix_1_numeric_00255_457,
      near_prefix_1_numeric_00256_457,
      near_prefix_1_numeric_00257_457,
      near_prefix_1_numeric_00258_457,
      near_prefix_1_numeric_00259_457,
      near_prefix_1_numeric_00260_457, trivial⟩

theorem near_prefix_1_join_00017_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 = [383634630657928331263, 487300670404803166207, 498650091216252698623, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1360574061077725959937, 1534538522631621049663] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00261_457,
      near_prefix_1_numeric_00262_457,
      near_prefix_1_numeric_00263_457,
      near_prefix_1_numeric_00264_457,
      near_prefix_1_numeric_00265_457,
      near_prefix_1_numeric_00266_457,
      near_prefix_1_numeric_00267_457,
      near_prefix_1_numeric_00268_457,
      near_prefix_1_numeric_00269_457,
      near_prefix_1_numeric_00270_457,
      near_prefix_1_numeric_00271_457,
      near_prefix_1_numeric_00272_457, trivial⟩

theorem near_prefix_1_join_00018_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 70243201813508792023 383634630657928331263 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 70243201813508792023 383634630657928331263 = [487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1360574061077725959937, 1371287748987116736511] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00273_457,
      near_prefix_1_numeric_00274_457,
      near_prefix_1_numeric_00275_457,
      near_prefix_1_numeric_00276_457,
      near_prefix_1_numeric_00277_457,
      near_prefix_1_numeric_00278_457,
      near_prefix_1_numeric_00279_457,
      near_prefix_1_numeric_00280_457,
      near_prefix_1_numeric_00281_457,
      near_prefix_1_numeric_00282_457,
      near_prefix_1_numeric_00283_457,
      near_prefix_1_numeric_00284_457, trivial⟩

theorem near_prefix_1_join_00019_457 : nearPrefixAtFirstCheck457 57541523965341613 40509232342592651263 70243201813508792023 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523965341613 40509232342592651263 70243201813508792023 = [104485412229994807747, 111400390403704158943, 117845041088275939327, 177917354031751407391, 202913604079687311403, 222800780807521697791, 342821937246779184127, 383634630657928331263, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_join_00010_457,
      near_prefix_1_join_00011_457,
      near_prefix_1_join_00012_457,
      near_prefix_1_join_00013_457,
      near_prefix_1_join_00014_457,
      near_prefix_1_join_00016_457,
      near_prefix_1_join_00017_457,
      near_prefix_1_join_00018_457,
      near_prefix_1_numeric_00285_457,
      near_prefix_1_numeric_00286_457,
      near_prefix_1_numeric_00287_457,
      near_prefix_1_numeric_00288_457,
      near_prefix_1_numeric_00289_457,
      near_prefix_1_numeric_00290_457,
      near_prefix_1_numeric_00291_457,
      near_prefix_1_numeric_00292_457,
      near_prefix_1_numeric_00293_457,
      near_prefix_1_numeric_00294_457, trivial⟩

#print axioms near_prefix_1_join_00019_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
