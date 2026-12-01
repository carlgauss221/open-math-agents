import Erdos1052Z11NearPrefixWeightTraversal457
import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin002Split02
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0039
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0040
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0041
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0042
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0043
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0044

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_join_00013_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 = [60336654983836014215167, 87762156118087246450687, 96363567882850084585471, 101141889185838745468927, 114073671855294082177663, 148273919618275713844207, 156608692452209862791167, 165925815675259499577343, 241345950371531281301503, 264999785091355018394623, 296547835363798594927867, 331851635704416170934271, 407753232717003907530751, 415567061348713106505727, 442706750321874050220031, 456295952696918576534533, 540157559966330609481727, 560660694985880372854783] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00012_457,
      near_prefix_0_numeric_00211_457,
      near_prefix_0_numeric_00212_457,
      near_prefix_0_numeric_00213_457,
      near_prefix_0_numeric_00214_457,
      near_prefix_0_numeric_00215_457,
      near_prefix_0_numeric_00216_457,
      near_prefix_0_numeric_00217_457,
      near_prefix_0_numeric_00218_457,
      near_prefix_0_numeric_00219_457,
      near_prefix_0_numeric_00220_457,
      near_prefix_0_numeric_00221_457,
      near_prefix_0_numeric_00222_457,
      near_prefix_0_numeric_00223_457,
      near_prefix_0_numeric_00224_457,
      near_prefix_0_numeric_00225_457,
      near_prefix_0_numeric_00226_457,
      near_prefix_0_numeric_00227_457, trivial⟩

#print axioms near_prefix_0_join_00013_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
