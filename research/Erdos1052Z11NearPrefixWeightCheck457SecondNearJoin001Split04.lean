import Erdos1052Z11NearPrefixWeightTraversal457
import Erdos1052Z11NearPrefixWeightCheck457SecondNearJoin001Split03
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0022
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0023
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0024
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0025
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0026
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0027

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_join_00009_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 = [60336654983836014215167, 87762156118087246450687, 96363567882850084585471, 101141889185838745468927, 114073671855294082177663, 156608692452209862791167, 165925815675259499577343, 241345950371531281301503, 264999785091355018394623, 313703467884924846486031, 407753232717003907530751, 415567061348713106505727, 442706750321874050220031, 456295952696918576534533, 540157559966330609481727, 560660694985880372854783] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_join_00008_457,
      near_prefix_2_numeric_00149_457,
      near_prefix_2_numeric_00150_457,
      near_prefix_2_numeric_00151_457,
      near_prefix_2_numeric_00152_457,
      near_prefix_2_numeric_00153_457,
      near_prefix_2_numeric_00154_457,
      near_prefix_2_numeric_00155_457,
      near_prefix_2_numeric_00156_457,
      near_prefix_2_numeric_00157_457,
      near_prefix_2_numeric_00158_457,
      near_prefix_2_numeric_00159_457,
      near_prefix_2_numeric_00160_457,
      near_prefix_2_numeric_00161_457,
      near_prefix_2_numeric_00162_457,
      near_prefix_2_numeric_00163_457, trivial⟩

#print axioms near_prefix_2_join_00009_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
