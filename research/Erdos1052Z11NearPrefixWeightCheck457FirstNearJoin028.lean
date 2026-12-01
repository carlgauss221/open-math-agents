import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin000
import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin005
import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin009
import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin018
import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin021
import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin023
import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin025
import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin026
import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin027
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0390
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0391

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_join_00140_457 : nearPrefixProfileCheck457 57541523965341613 25364273089539473407  = true := by
  unfold nearPrefixProfileCheck457
  have hChoices : nearPrefixFirstChoices488 57541523965341613 25364273089539473407  = [111400390403704158943, 117845041088275939327, 177917354031751407391, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 421232720687428272127, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00003_457,
      near_prefix_0_join_00029_457,
      near_prefix_0_join_00049_457,
      near_prefix_0_join_00090_457,
      near_prefix_0_join_00106_457,
      near_prefix_0_join_00115_457,
      near_prefix_0_join_00129_457,
      near_prefix_0_join_00133_457,
      near_prefix_0_join_00135_457,
      near_prefix_0_join_00136_457,
      near_prefix_0_join_00137_457,
      near_prefix_0_join_00138_457,
      near_prefix_0_join_00139_457,
      near_prefix_0_numeric_02264_457,
      near_prefix_0_numeric_02265_457,
      near_prefix_0_numeric_02266_457,
      near_prefix_0_numeric_02267_457,
      near_prefix_0_numeric_02268_457,
      near_prefix_0_numeric_02269_457, trivial⟩

#print axioms near_prefix_0_join_00140_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
