import Erdos1052Z11NearPrefixWeightCheck457FirstFartherJoin009
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0137
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0138
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0139
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0140
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0141
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0142
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0143
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0144
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0145
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0146
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0147

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_join_00050_457 : nearPrefixAtThirdCheck457 57541523965341613 40509232342592651263 117845041088275939327 222800780807521697791 314422407899058274303 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 40509232342592651263 117845041088275939327 222800780807521697791 314422407899058274303 = [342821937246779184127, 383634630657928331263, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00754_457,
      near_prefix_1_numeric_00755_457,
      near_prefix_1_numeric_00756_457,
      near_prefix_1_numeric_00757_457,
      near_prefix_1_numeric_00758_457,
      near_prefix_1_numeric_00759_457,
      near_prefix_1_numeric_00760_457,
      near_prefix_1_numeric_00761_457,
      near_prefix_1_numeric_00762_457,
      near_prefix_1_numeric_00763_457,
      near_prefix_1_numeric_00764_457,
      near_prefix_1_numeric_00765_457, trivial⟩

theorem near_prefix_1_join_00051_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 117845041088275939327 222800780807521697791 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 117845041088275939327 222800780807521697791 = [314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_join_00050_457,
      near_prefix_1_numeric_00766_457,
      near_prefix_1_numeric_00767_457,
      near_prefix_1_numeric_00768_457,
      near_prefix_1_numeric_00769_457,
      near_prefix_1_numeric_00770_457,
      near_prefix_1_numeric_00771_457,
      near_prefix_1_numeric_00772_457,
      near_prefix_1_numeric_00773_457,
      near_prefix_1_numeric_00774_457,
      near_prefix_1_numeric_00775_457,
      near_prefix_1_numeric_00776_457, trivial⟩

theorem near_prefix_1_join_00052_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 117845041088275939327 314422407899058274303 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 117845041088275939327 314422407899058274303 = [342821937246779184127, 383634630657928331263, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00777_457,
      near_prefix_1_numeric_00778_457,
      near_prefix_1_numeric_00779_457,
      near_prefix_1_numeric_00780_457,
      near_prefix_1_numeric_00781_457,
      near_prefix_1_numeric_00782_457,
      near_prefix_1_numeric_00783_457,
      near_prefix_1_numeric_00784_457, trivial⟩

theorem near_prefix_1_join_00053_457 : nearPrefixAtFirstCheck457 57541523965341613 40509232342592651263 117845041088275939327 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523965341613 40509232342592651263 117845041088275939327 = [177917354031751407391, 202913604079687311403, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_join_00047_457,
      near_prefix_1_join_00049_457,
      near_prefix_1_join_00051_457,
      near_prefix_1_join_00052_457,
      near_prefix_1_numeric_00785_457,
      near_prefix_1_numeric_00786_457,
      near_prefix_1_numeric_00787_457,
      near_prefix_1_numeric_00788_457,
      near_prefix_1_numeric_00789_457,
      near_prefix_1_numeric_00790_457,
      near_prefix_1_numeric_00791_457, trivial⟩

theorem near_prefix_1_join_00054_457 : nearPrefixAtFirstCheck457 57541523965341613 40509232342592651263 177917354031751407391 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523965341613 40509232342592651263 177917354031751407391 = [202913604079687311403, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00792_457,
      near_prefix_1_numeric_00793_457,
      near_prefix_1_numeric_00794_457,
      near_prefix_1_numeric_00795_457,
      near_prefix_1_numeric_00796_457,
      near_prefix_1_numeric_00797_457,
      near_prefix_1_numeric_00798_457,
      near_prefix_1_numeric_00799_457,
      near_prefix_1_numeric_00800_457, trivial⟩

#print axioms near_prefix_1_join_00054_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
