import Erdos1052Z11NearPrefixWeightTraversal457
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0019
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0020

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

theorem near_prefix_2_join_00008_457_chunk_02 : ([(1631012930868015630123007,19,281), (1686099172564303536038911,10,272), (1725364309386117604118881,1,263), (1725369245707127747109217,1,263), (1825183993901852376292147,2,264), (1886828195807397859555327,11,273), (1915688278889500021618687,11,273)] : List ScoredRow488).all
    (fun row => nearPrefixLateCheck457 true 3 6 row.1
      (extendProducts (nearPrefixProducts 57541523968855453 25364273089539473407 [117845041088275939327, 1684930904856882839551, 3011361496229313396223, 60336654983836014215167]) row.1) (177 + row.2.1)) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00110_457,
      near_prefix_2_numeric_00111_457,
      near_prefix_2_numeric_00112_457,
      near_prefix_2_numeric_00113_457,
      near_prefix_2_numeric_00114_457,
      near_prefix_2_numeric_00115_457,
      near_prefix_2_numeric_00116_457, trivial⟩

#print axioms near_prefix_2_join_00008_457_chunk_02

end OMA.Erdos1052Z11NearPrefixWeightCheck457
