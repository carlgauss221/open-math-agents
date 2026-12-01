import Erdos1052Z11NearPrefixWeightTraversal457
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0034
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0035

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

theorem near_prefix_0_join_00012_457_chunk_00 : ([(884853459267654991628287,11,273), (885413500643748100440061,1,263), (1159193297435673647611903,15,277), (1176923785993362137022463,17,279), (1176923801435214492729343,21,283), (1184353236669837087358207,8,270), (1186191341455798014309631,8,270)] : List ScoredRow488).all
    (fun row => nearPrefixLateCheck457 true 3 6 row.1
      (extendProducts (nearPrefixProducts 57541523965341613 25364273089539473407 [117845041088275939327, 1684930904856882839551, 3011361496229313396223, 60336654983836014215167]) row.1) (177 + row.2.1)) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00158_457,
      near_prefix_0_numeric_00159_457,
      near_prefix_0_numeric_00160_457,
      near_prefix_0_numeric_00161_457,
      near_prefix_0_numeric_00162_457,
      near_prefix_0_numeric_00163_457,
      near_prefix_0_numeric_00164_457, trivial⟩

#print axioms near_prefix_0_join_00012_457_chunk_00

end OMA.Erdos1052Z11NearPrefixWeightCheck457
