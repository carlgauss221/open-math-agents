import Erdos1052Z11NearPrefixWeightTraversal457
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0036
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0037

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

theorem near_prefix_0_join_00012_457_chunk_03 : ([(1995983545048621501322707,2,264), (1995983545048621501322743,3,265), (2160630238859330502701887,6,268), (2242643004939868120804147,2,264), (2242643034364510981495027,2,264), (2509627993847287801106431,12,274), (2650699191257238008233741,1,263)] : List ScoredRow488).all
    (fun row => nearPrefixLateCheck457 true 3 6 row.1
      (extendProducts (nearPrefixProducts 57541523965341613 25364273089539473407 [117845041088275939327, 1684930904856882839551, 3011361496229313396223, 60336654983836014215167]) row.1) (177 + row.2.1)) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00179_457,
      near_prefix_0_numeric_00180_457,
      near_prefix_0_numeric_00181_457,
      near_prefix_0_numeric_00182_457,
      near_prefix_0_numeric_00183_457,
      near_prefix_0_numeric_00184_457,
      near_prefix_0_numeric_00185_457, trivial⟩

#print axioms near_prefix_0_join_00012_457_chunk_03

end OMA.Erdos1052Z11NearPrefixWeightCheck457
