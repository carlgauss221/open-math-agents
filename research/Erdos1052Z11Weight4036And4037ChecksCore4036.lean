import Erdos1052Z11Weight4036And4037ChecksKernel

namespace OMA.Erdos1052Z11Weight4036And4037Checks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

theorem weight_4036_core_checked : weight4036And4037CoreCheck 4036 = true := by
  decide +kernel

#print axioms weight_4036_core_checked

end OMA.Erdos1052Z11Weight4036And4037Checks
