import Erdos1052Z11FarHighBinaryDivisorData

namespace OMA.Erdos1052Z11FarHighBinaryDivisorCertificate

set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

theorem far_high_binary_pages_40_checked :
    (List.range' 40 5).all farHighBinaryPageCheck = true := by
  decide +kernel

end OMA.Erdos1052Z11FarHighBinaryDivisorCertificate
