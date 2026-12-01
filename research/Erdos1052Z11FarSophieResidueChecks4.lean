import Erdos1052Z11FarSophieResidueWindow

namespace OMA.Erdos1052Z11FarSophieResidueWindow

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 53000

theorem far_sophie_window_checked_21 : farSophieResidueWindowCheck 24007 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_22 : farSophieResidueWindowCheck 25031 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_23 : farSophieResidueWindowCheck 26055 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_24 : farSophieResidueWindowCheck 27079 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_25 : farSophieResidueWindowCheck 28103 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_26 : farSophieResidueWindowCheck 29127 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_27 : farSophieResidueWindowCheck 30151 512 = true := by
  decide +kernel

end OMA.Erdos1052Z11FarSophieResidueWindow
