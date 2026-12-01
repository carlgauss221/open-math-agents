import Erdos1052Z11NearPrefixWeightTraversal457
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

theorem near_prefix_0_join_00012_457_chunk_04 : ([(2755583943089070897861373,1,263), (3059542147760114316681391,4,266), (3450738447869656377342463,9,271), (3541654002574992401758207,11,273), (3567284557698361578221791,5,267), (3650367991050600437972287,6,268), (3831376557779000043241471,40,302)] : List ScoredRow488).all
    (fun row => nearPrefixLateCheck457 true 3 6 row.1
      (extendProducts (nearPrefixProducts 57541523965341613 25364273089539473407 [117845041088275939327, 1684930904856882839551, 3011361496229313396223, 60336654983836014215167]) row.1) (177 + row.2.1)) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00186_457,
      near_prefix_0_numeric_00187_457,
      near_prefix_0_numeric_00188_457,
      near_prefix_0_numeric_00189_457,
      near_prefix_0_numeric_00190_457,
      near_prefix_0_numeric_00191_457,
      near_prefix_0_numeric_00192_457, trivial⟩

#print axioms near_prefix_0_join_00012_457_chunk_04

end OMA.Erdos1052Z11NearPrefixWeightCheck457
