import Erdos1052Z11FarSophieResidueWindow

namespace OMA.Erdos1052Z11FarSophieResidueWindow

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 53000

theorem far_sophie_window_checked_00 : farSophieResidueWindowCheck 2503 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_01 : farSophieResidueWindowCheck 3527 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_02 : farSophieResidueWindowCheck 4551 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_03 : farSophieResidueWindowCheck 5575 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_04 : farSophieResidueWindowCheck 6599 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_05 : farSophieResidueWindowCheck 7623 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_06 : farSophieResidueWindowCheck 8647 512 = true := by
  decide +kernel

end OMA.Erdos1052Z11FarSophieResidueWindow
