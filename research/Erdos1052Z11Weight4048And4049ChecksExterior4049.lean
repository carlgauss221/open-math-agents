import Erdos1052Z11Weight4048And4049ChecksKernel

namespace OMA.Erdos1052Z11Weight4048And4049Checks

set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 7000

theorem weight_4049_exterior_checked : weight4048And4049ExteriorCheck 4049 0 20 = true := by
  decide +kernel

#print axioms weight_4049_exterior_checked

end OMA.Erdos1052Z11Weight4048And4049Checks
