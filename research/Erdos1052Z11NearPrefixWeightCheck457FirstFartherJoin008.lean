import Erdos1052Z11NearPrefixWeightCheck457FirstFartherJoin007
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0112
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0113
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0115
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0116
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0117
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0118
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0119
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0120
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0121
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0122
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0123
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0124
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0125

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_join_00040_457 : nearPrefixAtThirdCheck457 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 383634630657928331263 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 383634630657928331263 = [487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1360574061077725959937, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00630_457,
      near_prefix_1_numeric_00631_457,
      near_prefix_1_numeric_00632_457,
      near_prefix_1_numeric_00633_457,
      near_prefix_1_numeric_00634_457,
      near_prefix_1_numeric_00635_457,
      near_prefix_1_numeric_00636_457,
      near_prefix_1_numeric_00637_457,
      near_prefix_1_numeric_00638_457,
      near_prefix_1_numeric_00639_457,
      near_prefix_1_numeric_00640_457,
      near_prefix_1_numeric_00641_457,
      near_prefix_1_numeric_00642_457,
      near_prefix_1_numeric_00643_457,
      near_prefix_1_numeric_00644_457, trivial⟩

theorem near_prefix_1_join_00041_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 = [177917354031751407391, 202913604079687311403, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1360574061077725959937, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00608_457,
      near_prefix_1_numeric_00609_457,
      near_prefix_1_join_00039_457,
      near_prefix_1_numeric_00628_457,
      near_prefix_1_numeric_00629_457,
      near_prefix_1_join_00040_457,
      near_prefix_1_numeric_00645_457,
      near_prefix_1_numeric_00646_457,
      near_prefix_1_numeric_00647_457,
      near_prefix_1_numeric_00648_457,
      near_prefix_1_numeric_00649_457,
      near_prefix_1_numeric_00650_457,
      near_prefix_1_numeric_00651_457,
      near_prefix_1_numeric_00652_457,
      near_prefix_1_numeric_00653_457,
      near_prefix_1_numeric_00654_457,
      near_prefix_1_numeric_00655_457,
      near_prefix_1_numeric_00656_457, trivial⟩

theorem near_prefix_1_join_00042_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 = [202913604079687311403, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 921302829984080986111, 935394667426513682431, 942757631008264484863] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00657_457,
      near_prefix_1_numeric_00658_457,
      near_prefix_1_numeric_00659_457,
      near_prefix_1_numeric_00660_457,
      near_prefix_1_numeric_00661_457,
      near_prefix_1_numeric_00662_457,
      near_prefix_1_numeric_00663_457,
      near_prefix_1_numeric_00664_457,
      near_prefix_1_numeric_00665_457,
      near_prefix_1_numeric_00666_457,
      near_prefix_1_numeric_00667_457,
      near_prefix_1_numeric_00668_457, trivial⟩

theorem near_prefix_1_join_00043_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 111400390403704158943 202913604079687311403 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 111400390403704158943 202913604079687311403 = [222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 921302829984080986111, 935394667426513682431] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00669_457,
      near_prefix_1_numeric_00670_457,
      near_prefix_1_numeric_00671_457,
      near_prefix_1_numeric_00672_457,
      near_prefix_1_numeric_00673_457,
      near_prefix_1_numeric_00674_457,
      near_prefix_1_numeric_00675_457,
      near_prefix_1_numeric_00676_457,
      near_prefix_1_numeric_00677_457,
      near_prefix_1_numeric_00678_457, trivial⟩

theorem near_prefix_1_join_00044_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 111400390403704158943 222800780807521697791 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 111400390403704158943 222800780807521697791 = [314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 921302829984080986111, 935394667426513682431, 942757631008264484863] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00679_457,
      near_prefix_1_numeric_00680_457,
      near_prefix_1_numeric_00681_457,
      near_prefix_1_numeric_00682_457,
      near_prefix_1_numeric_00683_457,
      near_prefix_1_numeric_00684_457,
      near_prefix_1_numeric_00685_457,
      near_prefix_1_numeric_00686_457,
      near_prefix_1_numeric_00687_457,
      near_prefix_1_numeric_00688_457, trivial⟩

#print axioms near_prefix_1_join_00044_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
