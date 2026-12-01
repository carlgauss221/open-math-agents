import Erdos1052Z11NearPrefixWeightTraversal457
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0037
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0038

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

open OMA.Erdos1052Z11NearPrefixWeightCheck488
  (ScoredRow488 nearPrefixWeight488 near_prefix_checks_append_488)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)

theorem near_prefix_0_join_00012_457_chunk_05 : ([(3991967090097243002645503,10,272), (4351706402159323605860023,3,265), (4485286009879736241608293,1,263), (4571237672707195751309311,13,275), (4571250749223168055967743,41,303), (4603458474050112194084863,19,281), (4744764790175243696918527,12,274)] : List ScoredRow488).all
    (fun row => nearPrefixLateCheck457 true 3 6 row.1
      (extendProducts (nearPrefixProducts 57541523965341613 25364273089539473407 [117845041088275939327, 1684930904856882839551, 3011361496229313396223, 60336654983836014215167]) row.1) (177 + row.2.1)) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00193_457,
      near_prefix_0_numeric_00194_457,
      near_prefix_0_numeric_00195_457,
      near_prefix_0_numeric_00196_457,
      near_prefix_0_numeric_00197_457,
      near_prefix_0_numeric_00198_457,
      near_prefix_0_numeric_00199_457, trivial⟩

#print axioms near_prefix_0_join_00012_457_chunk_05

end OMA.Erdos1052Z11NearPrefixWeightCheck457
