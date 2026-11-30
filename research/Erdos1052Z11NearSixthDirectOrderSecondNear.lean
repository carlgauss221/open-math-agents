import Erdos1052Z11NearSixthDirectOrderNumeric

namespace OMA.Erdos1052Z11NearSixthDirectOrderNumeric

set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

theorem second_near_checks :
    (List.range 28).all (coreOrderCheck 57541523968855453 25364273089539473407) = true ∧
      (List.range 9).all (knownSourceOrderCheck 57541523968855453 25364273089539473407) = true := by
  exact ⟨by decide +kernel, by decide +kernel⟩

end OMA.Erdos1052Z11NearSixthDirectOrderNumeric
