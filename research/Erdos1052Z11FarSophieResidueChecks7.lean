import Erdos1052Z11FarSophieResidueWindow

namespace OMA.Erdos1052Z11FarSophieResidueWindow

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 53000

theorem far_sophie_window_checked_42 : farSophieResidueWindowCheck 45511 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_43 : farSophieResidueWindowCheck 46535 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_44 : farSophieResidueWindowCheck 47559 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_45 : farSophieResidueWindowCheck 48583 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_46 : farSophieResidueWindowCheck 49607 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_47 : farSophieResidueWindowCheck 50631 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_48 : farSophieResidueWindowCheck 51655 227 = true := by
  decide +kernel

end OMA.Erdos1052Z11FarSophieResidueWindow
