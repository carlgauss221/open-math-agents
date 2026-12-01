import Erdos1052Z11Weight4048And4049ChecksKernel

namespace OMA.Erdos1052Z11Weight4048And4049Checks

set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 7000

theorem weight_4048_core_checked : weight4048And4049CoreCheck 4048 0 23 = true := by
  decide +kernel

#print axioms weight_4048_core_checked

end OMA.Erdos1052Z11Weight4048And4049Checks
