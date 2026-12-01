import Erdos1052Z11FarSophieResidueWindow

namespace OMA.Erdos1052Z11FarSophieResidueWindow

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 53000

theorem far_sophie_window_checked_35 : farSophieResidueWindowCheck 38343 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_36 : farSophieResidueWindowCheck 39367 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_37 : farSophieResidueWindowCheck 40391 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_38 : farSophieResidueWindowCheck 41415 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_39 : farSophieResidueWindowCheck 42439 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_40 : farSophieResidueWindowCheck 43463 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_41 : farSophieResidueWindowCheck 44487 512 = true := by
  decide +kernel

end OMA.Erdos1052Z11FarSophieResidueWindow
