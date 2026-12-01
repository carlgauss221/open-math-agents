import Erdos1052Z11Weight4038And4039ChecksKernel

namespace OMA.Erdos1052Z11Weight4038And4039Checks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

theorem weight_4039_core_checked : weight4038And4039CoreCheck 4039 = true := by
  decide +kernel

#print axioms weight_4039_core_checked

end OMA.Erdos1052Z11Weight4038And4039Checks
