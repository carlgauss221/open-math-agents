import Erdos1052Z11NearPrefixWeightCheck457FirstFartherJoin008
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0126
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0127
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0128
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0129
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0130
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0131
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0132
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0133
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0134
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0135
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0136

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_join_00045_457 : nearPrefixAtFirstCheck457 57541523965341613 40509232342592651263 111400390403704158943 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523965341613 40509232342592651263 111400390403704158943 = [117845041088275939327, 177917354031751407391, 202913604079687311403, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_join_00041_457,
      near_prefix_1_join_00042_457,
      near_prefix_1_join_00043_457,
      near_prefix_1_join_00044_457,
      near_prefix_1_numeric_00689_457,
      near_prefix_1_numeric_00690_457,
      near_prefix_1_numeric_00691_457,
      near_prefix_1_numeric_00692_457,
      near_prefix_1_numeric_00693_457,
      near_prefix_1_numeric_00694_457,
      near_prefix_1_numeric_00695_457, trivial⟩

theorem near_prefix_1_join_00046_457 : nearPrefixAtThirdCheck457 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 222800780807521697791 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 222800780807521697791 = [314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1360574061077725959937, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00697_457,
      near_prefix_1_numeric_00698_457,
      near_prefix_1_numeric_00699_457,
      near_prefix_1_numeric_00700_457,
      near_prefix_1_numeric_00701_457,
      near_prefix_1_numeric_00702_457,
      near_prefix_1_numeric_00703_457,
      near_prefix_1_numeric_00704_457,
      near_prefix_1_numeric_00705_457,
      near_prefix_1_numeric_00706_457,
      near_prefix_1_numeric_00707_457,
      near_prefix_1_numeric_00708_457,
      near_prefix_1_numeric_00709_457,
      near_prefix_1_numeric_00710_457,
      near_prefix_1_numeric_00711_457,
      near_prefix_1_numeric_00712_457,
      near_prefix_1_numeric_00713_457,
      near_prefix_1_numeric_00714_457,
      near_prefix_1_numeric_00715_457, trivial⟩

theorem near_prefix_1_join_00047_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 = [202913604079687311403, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00696_457,
      near_prefix_1_join_00046_457,
      near_prefix_1_numeric_00716_457,
      near_prefix_1_numeric_00717_457,
      near_prefix_1_numeric_00718_457,
      near_prefix_1_numeric_00719_457,
      near_prefix_1_numeric_00720_457,
      near_prefix_1_numeric_00721_457,
      near_prefix_1_numeric_00722_457,
      near_prefix_1_numeric_00723_457,
      near_prefix_1_numeric_00724_457,
      near_prefix_1_numeric_00725_457,
      near_prefix_1_numeric_00726_457,
      near_prefix_1_numeric_00727_457, trivial⟩

theorem near_prefix_1_join_00048_457 : nearPrefixAtThirdCheck457 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 222800780807521697791 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 222800780807521697791 = [314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00728_457,
      near_prefix_1_numeric_00729_457,
      near_prefix_1_numeric_00730_457,
      near_prefix_1_numeric_00731_457,
      near_prefix_1_numeric_00732_457,
      near_prefix_1_numeric_00733_457,
      near_prefix_1_numeric_00734_457,
      near_prefix_1_numeric_00735_457,
      near_prefix_1_numeric_00736_457,
      near_prefix_1_numeric_00737_457,
      near_prefix_1_numeric_00738_457,
      near_prefix_1_numeric_00739_457,
      near_prefix_1_numeric_00740_457,
      near_prefix_1_numeric_00741_457,
      near_prefix_1_numeric_00742_457, trivial⟩

theorem near_prefix_1_join_00049_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 = [222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_join_00048_457,
      near_prefix_1_numeric_00743_457,
      near_prefix_1_numeric_00744_457,
      near_prefix_1_numeric_00745_457,
      near_prefix_1_numeric_00746_457,
      near_prefix_1_numeric_00747_457,
      near_prefix_1_numeric_00748_457,
      near_prefix_1_numeric_00749_457,
      near_prefix_1_numeric_00750_457,
      near_prefix_1_numeric_00751_457,
      near_prefix_1_numeric_00752_457,
      near_prefix_1_numeric_00753_457, trivial⟩

#print axioms near_prefix_1_join_00049_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
