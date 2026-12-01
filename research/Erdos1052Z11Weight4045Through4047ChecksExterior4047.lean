import Erdos1052Z11Weight4045Through4047ChecksKernel

namespace OMA.Erdos1052Z11Weight4045Through4047Checks

set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 7000

theorem weight_4047_exterior_checked : weight4045Through4047ExteriorCheck 4047 0 4 = true := by
  decide +kernel

#print axioms weight_4047_exterior_checked

end OMA.Erdos1052Z11Weight4045Through4047Checks
