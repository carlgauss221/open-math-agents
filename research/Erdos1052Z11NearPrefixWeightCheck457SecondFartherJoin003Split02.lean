import Erdos1052Z11NearPrefixWeightTraversal457
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherJoin001
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherJoin002
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherJoin003Split00
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherJoin003Split01
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0042
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0043
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0044

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_3_join_00017_457 : nearPrefixAtFirstCheck457 57541523968855453 40509232342592651263 70243201813508792023 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523968855453 40509232342592651263 70243201813508792023 = [104485412229994807747, 117845041088275939327, 177917354031751407391, 202913604079687311403, 222800780807521697791, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_join_00009_457,
      near_prefix_3_join_00010_457,
      near_prefix_3_join_00011_457,
      near_prefix_3_join_00012_457,
      near_prefix_3_join_00014_457,
      near_prefix_3_join_00015_457,
      near_prefix_3_join_00016_457,
      near_prefix_3_numeric_00233_457,
      near_prefix_3_numeric_00234_457,
      near_prefix_3_numeric_00235_457,
      near_prefix_3_numeric_00236_457,
      near_prefix_3_numeric_00237_457,
      near_prefix_3_numeric_00238_457,
      near_prefix_3_numeric_00239_457,
      near_prefix_3_numeric_00240_457,
      near_prefix_3_numeric_00241_457, trivial⟩

#print axioms near_prefix_3_join_00017_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
