import Erdos1052Z11NearSixthDirectOrderNumeric

namespace OMA.Erdos1052Z11NearSixthDirectOrderNumeric

set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

theorem second_farther_checks :
    (List.range 28).all (coreOrderCheck 57541523968855453 40509232342592651263) = true ∧
      (List.range 9).all (knownSourceOrderCheck 57541523968855453 40509232342592651263) = true := by
  exact ⟨by decide +kernel, by decide +kernel⟩

end OMA.Erdos1052Z11NearSixthDirectOrderNumeric
