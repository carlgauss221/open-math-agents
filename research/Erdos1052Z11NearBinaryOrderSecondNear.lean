import Erdos1052Z11NearBinaryOrderArithmetic

namespace OMA.Erdos1052Z11NearBinaryOrderArithmetic

open OMA.Erdos1052Z11NearFiveCandidateSupport (nearFirstFourCandidateList)

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem second_near_certificates :
    coreOrderCheck (nearFirstFourCandidateList 57541523968855453 25364273089539473407) = true ∧
    fifthCoreOrderCheck 57541523968855453 25364273089539473407 = true ∧
    (List.range 8).all (sourceOrderCheck 57541523968855453 25364273089539473407) = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end OMA.Erdos1052Z11NearBinaryOrderArithmetic
