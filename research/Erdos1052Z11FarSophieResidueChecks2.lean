import Erdos1052Z11FarSophieResidueWindow

namespace OMA.Erdos1052Z11FarSophieResidueWindow

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 53000

theorem far_sophie_window_checked_07 : farSophieResidueWindowCheck 9671 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_08 : farSophieResidueWindowCheck 10695 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_09 : farSophieResidueWindowCheck 11719 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_10 : farSophieResidueWindowCheck 12743 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_11 : farSophieResidueWindowCheck 13767 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_12 : farSophieResidueWindowCheck 14791 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_13 : farSophieResidueWindowCheck 15815 512 = true := by
  decide +kernel

end OMA.Erdos1052Z11FarSophieResidueWindow
