import Erdos1052Z11SingleNonseedCandidatesAt2558Base

namespace OMA.Erdos1052Z11SingleNonseedCandidatesAt2558

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 7000

theorem nonseed_coverage_2_checked : nonseedCoverageRange2558 4402 12 = true := by
  decide +kernel

end OMA.Erdos1052Z11SingleNonseedCandidatesAt2558
