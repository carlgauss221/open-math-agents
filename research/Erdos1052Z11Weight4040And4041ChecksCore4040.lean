import Erdos1052Z11Weight4040And4041ChecksKernel

namespace OMA.Erdos1052Z11Weight4040And4041Checks

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

theorem weight_4040_core_checked : weight4040And4041CoreCheck 4040 = true := by
  decide +kernel

#print axioms weight_4040_core_checked

end OMA.Erdos1052Z11Weight4040And4041Checks
