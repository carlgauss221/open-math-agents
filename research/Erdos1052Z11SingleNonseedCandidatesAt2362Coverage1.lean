import Erdos1052Z11SingleNonseedCandidatesAt2362Base

namespace OMA.Erdos1052Z11SingleNonseedCandidatesAt2362

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 7000

theorem nonseed_coverage_1_checked : nonseedCoverageRange2362 4054 11 = true := by
  decide +kernel

end OMA.Erdos1052Z11SingleNonseedCandidatesAt2362
