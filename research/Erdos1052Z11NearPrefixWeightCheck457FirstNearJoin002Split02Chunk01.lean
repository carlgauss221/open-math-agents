import Erdos1052Z11NearPrefixWeightTraversal457
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0035
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0036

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

theorem near_prefix_0_join_00012_457_chunk_01 : ([(1254813997384964160260863,8,270), (1254813997507323646333951,10,272), (1327406542818340180588543,11,273), (1377791971544535448930687,7,269), (1571367446443149456510463,9,271), (1571367446443149456572173,1,263), (1571367447174874444857343,70,332)] : List ScoredRow488).all
    (fun row => nearPrefixLateCheck457 true 3 6 row.1
      (extendProducts (nearPrefixProducts 57541523965341613 25364273089539473407 [117845041088275939327, 1684930904856882839551, 3011361496229313396223, 60336654983836014215167]) row.1) (177 + row.2.1)) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00165_457,
      near_prefix_0_numeric_00166_457,
      near_prefix_0_numeric_00167_457,
      near_prefix_0_numeric_00168_457,
      near_prefix_0_numeric_00169_457,
      near_prefix_0_numeric_00170_457,
      near_prefix_0_numeric_00171_457, trivial⟩

#print axioms near_prefix_0_join_00012_457_chunk_01

end OMA.Erdos1052Z11NearPrefixWeightCheck457
