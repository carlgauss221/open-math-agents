import Erdos1052Z11NearSevenLargeElevenSuccessorCoverageData
import Erdos1052Z11ElevenHalfIndex61390Data

namespace OMA.Erdos1052Z11NearSevenLargeElevenSuccessorCoverage

open OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve (extraElevenSurvivorBlock)

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem eleven_extended_list_checked_11 : (extraElevenSurvivorBlock 11).all
    (fun t => witnessTree.contains t || survivorTree.contains t) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSevenLargeElevenSuccessorCoverage
