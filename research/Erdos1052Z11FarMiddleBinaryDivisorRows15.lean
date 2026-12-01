import Erdos1052Z11FarMiddleBinaryDivisorData

namespace OMA.Erdos1052Z11FarMiddleBinaryDivisorCertificate

set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

theorem far_middle_binary_pages_15_checked :
    (List.range' 15 5).all farMiddleBinaryPageCheck = true := by
  decide +kernel

end OMA.Erdos1052Z11FarMiddleBinaryDivisorCertificate
