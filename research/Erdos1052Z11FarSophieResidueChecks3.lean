import Erdos1052Z11FarSophieResidueWindow

namespace OMA.Erdos1052Z11FarSophieResidueWindow

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 53000

theorem far_sophie_window_checked_14 : farSophieResidueWindowCheck 16839 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_15 : farSophieResidueWindowCheck 17863 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_16 : farSophieResidueWindowCheck 18887 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_17 : farSophieResidueWindowCheck 19911 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_18 : farSophieResidueWindowCheck 20935 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_19 : farSophieResidueWindowCheck 21959 512 = true := by
  decide +kernel

theorem far_sophie_window_checked_20 : farSophieResidueWindowCheck 22983 512 = true := by
  decide +kernel

end OMA.Erdos1052Z11FarSophieResidueWindow
