import Erdos1052Z11NearPrefixScoreTrees488Data
import Erdos1052Z11NearPrefixTailData488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearPrefixRankData488 (nearPrefixRows488 nearPrefixTailCap488)

set_option maxRecDepth 36000
set_option maxHeartbeats 22000000

theorem near_prefix_tree_rank6_valid_488 :
    (nearPrefixScoreTree488 6).valid = true := by
  decide +kernel

theorem near_prefix_tree_rank6_rows_488 :
    (nearPrefixScoreTree488 6).rows.map (fun row => (row.1,row.2.1)) = nearPrefixRows488 6 := by
  decide +kernel

theorem near_prefix_tree_rank6_scores_488 :
    (nearPrefixScoreTree488 6).rows.all
      (fun row => decide (row.2.2 = row.2.1 + nearPrefixTailCap488 6 row.1)) = true := by
  decide +kernel

#print axioms near_prefix_tree_rank6_valid_488
#print axioms near_prefix_tree_rank6_rows_488
#print axioms near_prefix_tree_rank6_scores_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
