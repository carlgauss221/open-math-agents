import Erdos1052Z11NearPrefixWeightTraversal457
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0022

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

theorem near_prefix_2_join_00008_457_chunk_06 : ([(4980041209378758845262643,2,264), (5019255987694575602150911,9,271), (5019255987694575602212687,4,266), (5019255989722787800875007,16,278), (5309626168607359317925183,6,268), (5488954748883709128637567,7,269), (5616794627116874309042047,7,269)] : List ScoredRow488).all
    (fun row => nearPrefixLateCheck457 true 3 6 row.1
      (extendProducts (nearPrefixProducts 57541523968855453 25364273089539473407 [117845041088275939327, 1684930904856882839551, 3011361496229313396223, 60336654983836014215167]) row.1) (177 + row.2.1)) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00138_457,
      near_prefix_2_numeric_00139_457,
      near_prefix_2_numeric_00140_457,
      near_prefix_2_numeric_00141_457,
      near_prefix_2_numeric_00142_457,
      near_prefix_2_numeric_00143_457,
      near_prefix_2_numeric_00144_457, trivial⟩

#print axioms near_prefix_2_join_00008_457_chunk_06

end OMA.Erdos1052Z11NearPrefixWeightCheck457
