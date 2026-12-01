import Erdos1052Z11SingleNonseedCandidatesAt2446Base

namespace OMA.Erdos1052Z11SingleNonseedCandidatesAt2446

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 7000

theorem fermat_block_10_checked :
    fermatBlock10.all (fun row => decide (fermatRowGood2446 row)) = true := by
  decide +kernel

end OMA.Erdos1052Z11SingleNonseedCandidatesAt2446
