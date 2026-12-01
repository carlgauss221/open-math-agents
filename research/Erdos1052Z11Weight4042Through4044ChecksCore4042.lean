import Erdos1052Z11Weight4042Through4044ChecksKernel

namespace OMA.Erdos1052Z11Weight4042Through4044Checks

set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 7000

theorem weight_4042_core_checked : weight4042Through4044CoreCheck 4042 = true := by
  decide +kernel

#print axioms weight_4042_core_checked

end OMA.Erdos1052Z11Weight4042Through4044Checks
