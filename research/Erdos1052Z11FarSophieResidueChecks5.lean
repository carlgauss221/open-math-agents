import Erdos1052Z11FarSophieResidueWindow

namespace OMA.Erdos1052Z11FarSophieResidueWindow

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 53000

theorem far_sophie_window_checked_28 : farSophieResidueWindowCheck 31175 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_29 : farSophieResidueWindowCheck 32199 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_30 : farSophieResidueWindowCheck 33223 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_31 : farSophieResidueWindowCheck 34247 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_32 : farSophieResidueWindowCheck 35271 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_33 : farSophieResidueWindowCheck 36295 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_34 : farSophieResidueWindowCheck 37319 512 = true := by
  decide +kernel

end OMA.Erdos1052Z11FarSophieResidueWindow
