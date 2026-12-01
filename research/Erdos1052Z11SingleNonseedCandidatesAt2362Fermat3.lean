import Erdos1052Z11SingleNonseedCandidatesAt2362Base

namespace OMA.Erdos1052Z11SingleNonseedCandidatesAt2362

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 7000

theorem fermat_block_3_checked :
    fermatBlock3.all (fun row => decide (fermatRowGood2362 row)) = true := by
  decide +kernel

end OMA.Erdos1052Z11SingleNonseedCandidatesAt2362
